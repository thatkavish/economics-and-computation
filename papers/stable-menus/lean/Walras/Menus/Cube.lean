module
public import Std

@[expose] public section

/-!
A finite cubical Sperner lemma, with no real numbers or topology.
A simplex is represented by a list of vertices. Incidences are counted
modulo two using Boolean xor. All the identities work in dimension zero.
-/

namespace Walras.Menus.Cube

variable {A B G : Type}

abbrev Eval (A : Type) := List A → Bool

def faces (f : Eval A) : Eval A
  | [] => false
  | x :: xs => f xs ^^ faces (fun l => f (x :: l)) xs

def prism (u v : A → B) (f : Eval B) : Eval A
  | [] => false
  | x :: xs => f (u x :: v x :: xs.map v) ^^
      prism u v (fun l => f (u x :: l)) xs

private theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_cancel (x y z : Bool) :
    (x ^^ (y ^^ (x ^^ z))) = (y ^^ z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem faces_add (f g : Eval A) (xs : List A) :
    faces (fun l => f l ^^ g l) xs = (faces f xs ^^ faces g xs) := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [faces]
    rw [ih (fun l => f (x::l)) (fun l => g (x::l))]
    exact xor_shuffle _ _ _ _

theorem faces_faces (f : Eval A) (xs : List A) :
    faces (faces f) xs = false := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [faces]
    rw [faces_add f (faces (fun l => f (x::l))), ih]
    simp

theorem faces_map (u : A → B) (f : Eval B) (xs : List A) :
    faces f (xs.map u) = faces (fun l => f (l.map u)) xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,faces]
    rw [ih]

theorem faces_congr (f g : Eval A) (xs : List A)
    (h : ∀ l, l ⊆ xs → f l = g l) : faces f xs = faces g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [faces,faces,h xs (List.subset_cons_of_subset x (List.Subset.refl _))]
    congr 1
    apply ih
    intro l sub
    apply h
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun eq => List.mem_cons.mpr (.inl eq))
      (fun m => List.mem_cons.mpr (.inr (sub m)))

theorem face_witness (f : Eval A) (xs : List A) (h : faces f xs = true) :
    ∃ l, l ⊆ xs ∧ f l = true := by
  induction xs generalizing f with
  | nil => simp [faces] at h
  | cons x xs ih =>
    rw [faces] at h
    by_cases he : f xs = true
    · exact ⟨xs,List.subset_cons_of_subset x (List.Subset.refl _),he⟩
    · have ht : faces (fun l => f (x::l)) xs = true := by simpa [he] using h
      obtain ⟨l,sub,ok⟩ := ih _ ht
      refine ⟨x::l,?_,ok⟩
      intro y hy
      exact (List.mem_cons.mp hy).elim (fun eq => List.mem_cons.mpr (.inl eq))
        (fun m => List.mem_cons.mpr (.inr (sub m)))

theorem prism_add (u v : A → B) (f g : Eval B) (xs : List A) :
    prism u v (fun l => f l ^^ g l) xs = (prism u v f xs ^^ prism u v g xs) := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [prism]
    rw [ih (fun l => f (u x::l)) (fun l => g (u x::l))]
    exact xor_shuffle _ _ _ _

private theorem prism_bool (a b c d e g : Bool) :
    ((b ^^ (c ^^ d)) ^^ (e ^^ (a ^^ c ^^ g))) = (a ^^ b ^^ (e ^^ (d ^^ g))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> rfl

theorem prism_faces (u v : A → B) (f : Eval B) (xs : List A) :
    prism u v (faces f) xs =
      (f (xs.map u) ^^ f (xs.map v) ^^ faces (prism u v f) xs) := by
  induction xs generalizing f with
  | nil => simp [prism,faces]
  | cons x xs ih =>
    let g : Eval B := fun l => f (u x :: l)
    let J : Eval B := fun l => f (u x :: v x :: l)
    simp only [List.map_cons,prism,faces]
    rw [prism_add u v f (faces g),ih g, faces_add (fun l => J (l.map v)) (prism u v g),
      faces_map v J]
    exact prism_bool _ _ _ _ _ _

theorem prism_witness (u v : A → B) (f : Eval B) (xs : List A)
    (h : prism u v f xs = true) :
    ∃ ys, f ys = true ∧ ∀ y ∈ ys, ∃ x ∈ xs, y = u x ∨ y = v x := by
  induction xs generalizing f with
  | nil => simp [prism] at h
  | cons x xs ih =>
    rw [prism] at h
    by_cases he : f (u x :: v x :: xs.map v) = true
    · refine ⟨_,he,?_⟩
      intro y hy
      simp only [List.mem_cons,List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨z,hz,rfl⟩
      · exact ⟨x,by simp,Or.inl rfl⟩
      · exact ⟨x,by simp,Or.inr rfl⟩
      · exact ⟨z,by simp [hz],Or.inr rfl⟩
    · have ht : prism u v (fun l => f (u x :: l)) xs = true := by simpa [he] using h
      obtain ⟨l,ok,sub⟩ := ih _ ht
      refine ⟨u x::l,ok,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨x,by simp,Or.inl rfl⟩
      · obtain ⟨z,hz,hz'⟩ := sub _ hm
        exact ⟨z,by simp [hz],hz'⟩

def sweep (u : Nat → A → A) (f : Eval A) : Nat → Eval A
  | 0 => fun _ => false
  | k+1 => fun xs => sweep u f k xs ^^ prism (u k) (u (k+1)) f xs

theorem sweep_witness (u : Nat → A → A) (f : Eval A) (k : Nat) (xs : List A)
    (h : sweep u f k xs = true) :
    ∃ a, a < k ∧ ∃ ys, f ys = true ∧
      ∀ y ∈ ys, ∃ x ∈ xs, y = u a x ∨ y = u (a+1) x := by
  induction k with
  | zero => simp [sweep] at h
  | succ k ih =>
    rw [sweep] at h
    by_cases he : sweep u f k xs = true
    · obtain ⟨a,ha,ys⟩ := ih he
      exact ⟨a,by omega,ys⟩
    · exact ⟨k,by omega,prism_witness _ _ _ _ (by simpa [he] using h)⟩

theorem sweep_add (u : Nat → A → A) (f g : Eval A) (k : Nat) (xs : List A) :
    sweep u (fun l => f l ^^ g l) k xs = (sweep u f k xs ^^ sweep u g k xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sweep,prism_add,ih]
    exact xor_shuffle _ _ _ _

private theorem sweep_bool (a b c d e : Bool) :
    ((a ^^ b ^^ c) ^^ (b ^^ d ^^ e)) = (a ^^ d ^^ (c ^^ e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem faces_zero (xs : List A) : faces (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [faces,ih]

theorem sweep_faces (u : Nat → A → A) (f : Eval A) (k : Nat) (xs : List A) :
    sweep u (faces f) k xs =
      (f (xs.map (u 0)) ^^ f (xs.map (u k)) ^^ faces (sweep u f k) xs) := by
  induction k with
  | zero => simp only [sweep, faces_zero, Bool.xor_self]
  | succ k ih =>
    simp only [sweep,ih,prism_faces,faces_add]
    exact sweep_bool _ _ _ _ _

section Grid
variable [DecidableEq G]

abbrev Vertex (G : Type) := G → Nat

def setCoord (x : G) (k : Nat) (z : Vertex G) : Vertex G :=
  fun y => if y = x then k else z y

def grid (k : Nat) : List G → Eval (Vertex G) → Bool
  | [], f => f [fun _ => 0]
  | x::xs, f => grid k xs (sweep (setCoord x) f k)

theorem grid_add (k : Nat) (goods : List G) (f g : Eval (Vertex G)) :
    grid k goods (fun l => f l ^^ g l) = (grid k goods f ^^ grid k goods g) := by
  induction goods generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [grid, grid, grid]
    have eq : sweep (setCoord x) (fun l => f l ^^ g l) k =
        fun l => sweep (setCoord x) f k l ^^ sweep (setCoord x) g k l :=
      funext (sweep_add _ _ _ _)
    rw [eq,ih]

def Adjacent (k : Nat) (l : List (Vertex G)) : Prop :=
  (∀ u ∈ l, ∀ x, u x ≤ k) ∧ (∀ u ∈ l, ∀ v ∈ l, ∀ x, u x ≤ v x+1)

/-- Any true evaluation has a witnessing small simplex. -/
theorem grid_witness {k : Nat} {goods : List G} {f : Eval (Vertex G)}
    (h : grid k goods f = true) : ∃ l, f l = true ∧ Adjacent k l := by
  induction goods generalizing f with
  | nil =>
    exact ⟨[fun _ => 0], h, by simp [Adjacent]⟩
  | cons x xs ih =>
    obtain ⟨l,hl,hb,hs⟩ := ih (f := sweep (setCoord x) f k) h
    obtain ⟨a,ha,ys,ok,fromL⟩ := sweep_witness _ _ _ _ hl
    refine ⟨ys,ok,?_,?_⟩
    · intro u hu y
      obtain ⟨v,hv,eq⟩ := fromL u hu
      have := hb v hv y
      rcases eq with rfl | rfl <;> simp only [setCoord] <;> split <;> omega
    · intro u hu v hv y
      obtain ⟨u',hu',eu⟩ := fromL u hu
      obtain ⟨v',hv',ev⟩ := fromL v hv
      have := hs u' hu' v' hv' y
      rcases eu with rfl | rfl <;> rcases ev with rfl | rfl <;>
        simp only [setCoord] <;> split <;> omega

theorem grid_zero {k : Nat} {goods : List G} {f : Eval (Vertex G)}
    (h : ∀ l, f l = false) : grid k goods f = false := by
  by_cases hx : grid k goods f = true
  · obtain ⟨l,hl,_⟩ := grid_witness hx
    simp [h] at hl
  · simp [hx]

def SideZero (k : Nat) (goods : List G) (f : Eval (Vertex G)) : Prop :=
  ∀ y ∈ goods, ∀ b, b = 0 ∨ b = k → ∀ l, (∀ z ∈ l, z y = b) → f l = false

theorem sweep_side {k : Nat} {goods : List G} {x : G} {f : Eval (Vertex G)}
    (h : SideZero k goods f) (out : x ∉ goods) :
    SideZero k goods (sweep (setCoord x) f k) := by
  intro y hy b hb l flat
  have ne : y ≠ x := by intro eq; exact out (eq ▸ hy)
  by_cases hx : sweep (setCoord x) f k l = true
  · obtain ⟨a,_,ys,ok,found⟩ := sweep_witness _ _ _ _ hx
    have hz : f ys = false := by
      apply h y hy b hb
      intro w hw
      obtain ⟨z,hz,eq⟩ := found w hw
      rcases eq with rfl | rfl <;> simp [setCoord,ne,flat z hz]
    simp [hz] at ok
  · simp [hx]

theorem grid_boundary {k : Nat} {goods : List G} (nd : goods.Nodup)
    {f : Eval (Vertex G)} (h : SideZero k goods f) (zero : f [] = false) :
    grid k goods (faces f) = false := by
  induction goods generalizing f with
  | nil =>
    -- Empty-dimensional boundary has just the empty face.
    simp only [grid,faces,Bool.xor_false]
    exact zero
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    have sub : SideZero k xs f := fun y hy => h y (by simp [hy])
    have id0 (b : Nat) (hb : b = 0 ∨ b = k) :
        grid k xs (fun l => f (l.map (setCoord x b))) = false := by
      apply grid_zero
      intro l
      apply h x (by simp) b hb
      intro z hz
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      simp [setCoord]
    rw [grid,show sweep (setCoord x) (faces f) k = _ from funext (sweep_faces (setCoord x) f k)]
    rw [grid_add,grid_add,id0 0 (.inl rfl),id0 k (.inr rfl)]
    have emp : sweep (setCoord x) f k [] = false := by
      generalize k = t
      induction t with
      | zero => rfl
      | succ t ht => simp [sweep,prism,ht]
    simp [ih hn.2 (sweep_side sub hn.1) emp]

end Grid

def Allowed (ds : List G) (c : A → Option G) (l : List A) : Prop :=
  ∀ a ∈ l, ∀ x, c a = some x → x ∈ ds

open Classical in
noncomputable def colors (c : A → Option G) : List G → Eval A
  | [] => fun l => if Allowed [] c l then faces List.isEmpty l else false
  | x :: xs => fun l => if Allowed (x::xs) c l then faces (colors c xs) l else false

theorem color_map (c : B → Option G) (u : A → B) (ds : List G) (l : List A) :
    colors c ds (l.map u) = colors (fun x => c (u x)) ds l := by
  classical
  have al : Allowed ds c (l.map u) ↔ Allowed ds (fun x => c (u x)) l := by
    simp [Allowed, List.mem_map]
  induction ds generalizing l with
  | nil =>
    simp only [colors,faces_map,al]
    simp
  | cons x ds ih =>
    simp only [colors,faces_map,al]
    congr 1
    apply faces_congr
    intro ys _
    apply ih
    simp [Allowed, List.mem_map]

/-- On allowed lists, a color test is a coboundary. Applying faces again
cancels every codimension-two incidence twice. -/
theorem colors_twice (c : A → Option G) (ds : List G) (l : List A)
    (h : Allowed ds c l) : faces (colors c ds) l = false := by
  have sub (ys) (hy : ys ⊆ l) : Allowed ds c ys :=
    fun a ha => h a (hy ha)
  cases ds with
  | nil =>
    rw [faces_congr _ (faces List.isEmpty) _ (by
      intro ys hy
      rw [colors]
      simp [sub ys hy])]
    exact faces_faces _ _
  | cons x ds =>
    rw [faces_congr _ (faces (colors c ds)) _ (by
      intro ys hy
      rw [colors]
      simp [sub ys hy])]
    exact faces_faces _ _

theorem colors_hit {c : A → Option G} {ds : List G} {l : List A}
    (h : colors c ds l = true) :
    (∃ a ∈ l, c a = none) ∧ ∀ i ∈ ds, ∃ a ∈ l, c a = some i := by
  classical
  induction ds generalizing l with
  | nil =>
    simp only [colors] at h
    split at h
    · next ok =>
      cases l with
      | nil => simp [faces] at h
      | cons a xs =>
        refine ⟨⟨a,by simp,?_⟩,by simp⟩
        cases eq : c a with
        | none => rfl
        | some i => exact False.elim (by simpa using ok a (by simp) i eq)
    · contradiction
  | cons x ds ih =>
    simp only [colors] at h
    split at h
    · next ok =>
      obtain ⟨ys,sub,yes⟩ := face_witness _ _ h
      obtain ⟨⟨a,ha,zero⟩,tail⟩ := ih yes
      refine ⟨⟨a,sub ha,zero⟩,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hin
      · apply Classical.byContradiction
        intro missed
        have fewer : Allowed ds c l := by
          intro z hz j hj
          apply (List.mem_cons.mp (ok z hz j hj)).resolve_left
          intro eq
          exact missed ⟨z,hz,eq ▸ hj⟩
        have hh := colors_twice c ds l fewer
        simp [hh] at h
      · obtain ⟨z,hz,hj⟩ := tail i hin
        exact ⟨z,sub hz,hj⟩
    · contradiction

section Labeled
variable [DecidableEq G]

structure Legal (k : Nat) (ds : List G) (c : Vertex G → Option G) : Prop where
  valid : ∀ z x, c z = some x → x ∈ ds
  bottom : ∀ z x, x ∈ ds → z x = 0 → c z ≠ none
  top : ∀ z x, z x = k → c z ≠ some x

variable {k : Nat} {ds : List G} {c : Vertex G → Option G}

omit [DecidableEq G] in
theorem legal_sides (h : Legal k ds c) : SideZero k ds (colors c ds) := by
  intro x hx b hb zs flat
  by_cases hh : colors c ds zs = true
  · obtain ⟨⟨a,ha,h0⟩,others⟩ := colors_hit hh
    obtain ⟨v,hv,hv'⟩ := others x hx
    rcases hb with rfl | rfl
    · exact False.elim (h.bottom a x hx (flat _ ha) h0)
    · exact False.elim (h.top v x (flat _ hv) hv')
  · simp [hh]

theorem sweep_empty (u : Nat → A → A) (f : Eval A) (k : Nat) :
    sweep u f k [] = false := by
  induction k with
  | zero => rfl
  | succ i ih => simp [sweep,prism,ih]

/-- Inductive parity. Nonzero parity suffices. The color predicate only
tests membership of labels, with no decidability requirement on rankings. -/
theorem grid_colors (h : Legal k ds c) (nd : ds.Nodup) :
    grid k ds (colors c ds) = true := by
  classical
  induction ds generalizing c with
  | nil =>
    have va (l) : Allowed [] c l := fun v _ => h.valid v
    simp [grid,colors,va,faces]
  | cons x ds ih =>
    have low (l : List (Vertex G)) : colors c ds (l.map (setCoord x 0)) = false := by
      by_cases he : colors c ds (l.map (setCoord x 0)) = true
      · obtain ⟨a,ha,h0⟩ := (colors_hit he).1
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
        exact False.elim (h.bottom _ x (by simp) (by simp [setCoord]) h0)
      · simp [he]
    have hn := List.nodup_cons.mp nd
    have topLegal : Legal k ds (fun v => c (setCoord x k v)) := by
      constructor
      · intro v y hy
        apply (List.mem_cons.mp (h.valid _ y hy)).resolve_left
        intro eq
        subst y
        exact h.top _ x (by simp [setCoord]) hy
      · intro v y hy hv
        have ne : y ≠ x := by intro eq; exact hn.1 (eq ▸ hy)
        exact h.bottom _ y (by simp [hy]) (by simp [setCoord,ne,hv])
      · intro v y hv
        apply h.top
        simp [setCoord,hv]
    have side : SideZero k ds (colors c ds) := by
      intro y hy b hb l flat
      by_cases he : colors c ds l = true
      · obtain ⟨⟨a,ha,h0⟩,others⟩ := colors_hit he
        obtain ⟨v,hv,hv'⟩ := others y hy
        rcases hb with rfl | rfl
        · exact False.elim (h.bottom a y (by simp [hy]) (flat _ ha) h0)
        · exact False.elim (h.top v y (flat _ hv) hv')
      · simp [he]
    have whole : colors c (x::ds) = faces (colors c ds) := by
      funext l
      have va : Allowed (x::ds) c l := fun v _ => h.valid v
      simp only [colors,va,↓reduceIte]
    have topMap : (fun l => colors c ds (l.map (setCoord x k))) =
        colors (fun v => c (setCoord x k v)) ds := funext (color_map c _ ds)
    rw [whole,grid,show sweep (setCoord x) (faces (colors c ds)) k = _
      from funext (sweep_faces (setCoord x) (colors c ds) k)]
    rw [grid_add,grid_add,grid_zero low,topMap,ih topLegal hn.2,
      grid_boundary hn.2 (sweep_side side hn.1) (sweep_empty _ _ _)]
    rfl

/-- Multidimensional discrete intermediate value lemma. Label zero is none
and every other label is a listed coordinate. Return one none-labelled vertex
and one adjacent vertex for every coordinate label. -/
theorem discrete (h : Legal k ds c) (nd : ds.Nodup) :
    ∃ z, c z = none ∧ (∀ i, z i ≤ k) ∧
      ∀ i ∈ ds, ∃ v, c v = some i ∧ (∀ j, z j ≤ v j + 1) ∧ (∀ j, v j ≤ z j + 1) := by
  obtain ⟨l,hl,hb,hadj⟩ := grid_witness (grid_colors h nd)
  obtain ⟨⟨z,hz,h0⟩,rest⟩ := colors_hit hl
  refine ⟨z,h0,hb z hz,?_⟩
  intro i hi
  obtain ⟨v,hv,ok⟩ := rest i hi
  exact ⟨v,ok,hadj z hz v hv,hadj v hv z hz⟩

end Labeled
end Walras.Menus.Cube
