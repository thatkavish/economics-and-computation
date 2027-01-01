module
public import Walras.Menus.Cube

@[expose] public section

/-! A discrete prefix theorem. All weights are integers, and no real-valued
fixed point is invoked. Unit credit per coordinate is discarded to compensate
for the diameter of the witnessing simplex. -/
namespace Walras.Menus.Prefix
variable {V G A B : Type}

def total (xs : List A) (f : A → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_cons (x : A) (xs : List A) (f : A → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

@[simp] theorem total_nil (f : A → Nat) : total [] f = 0 := rfl

theorem total_mono {xs : List A} {f g : A → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem add_total (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [total_cons,ih]; omega

theorem constant (xs : List A) (c : Nat) :
    total xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [total_cons,List.length_cons, Nat.succ_mul,ih]
    omega

theorem factor (xs : List A) (c : Nat) (f : A → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [total_cons, Nat.mul_add,ih]

theorem exchange (xs : List A) (ys : List B) (f : A → B → Nat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [constant]
  | cons a xs ih => simp only [total_cons,ih,add_total]

theorem term {xs : List A} {a : A} (h : a ∈ xs) (f : A → Nat) :
    f a ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

theorem as_count (xs : List A) (p : A → Bool) :
    total xs (fun a => if p a then 1 else 0) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total_cons, ih, List.filter_cons]
    cases h : p a <;> simp [Nat.add_comm]

theorem extremal (xs : List A) (rank : A → Nat) (p : A → Prop) :
    (∀ a ∈ xs, ¬ p a) ∨
      ∃ a ∈ xs, p a ∧ ∀ b ∈ xs, p b → rank a ≤ rank b := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forall_mem_cons]
    rcases ih with h | ⟨b,hb,hp,hmin⟩
    · by_cases ha : p a
      · exact .inr ⟨a,by simp,ha,fun _ => Nat.le_refl _,fun x hx px => (h x hx px).elim⟩
      · exact .inl ⟨ha,h⟩
    · by_cases ha : p a ∧ rank a ≤ rank b
      · exact .inr ⟨a,by simp,ha.1,fun _ => Nat.le_refl _,
          fun x hx px => Nat.le_trans ha.2 (hmin x hx px)⟩
      · exact .inr ⟨b,by simp [hb],hp, fun pa => by
          have : ¬rank a ≤ rank b := fun le => ha ⟨pa, le⟩
          omega, hmin⟩

def pref (U : List G) (r w : G → Nat) (j : G) :=
  total U (fun x => if r j ≤ r x then w x else 0)

def short (U : List G) (r : V → G → Nat) (w : G → Nat) (k : Nat) (j : G) (v : V) :=
  decide (pref U (r v) w j < k)

def num (P : List V) (U : List G) (r : V → G → Nat) (w : G → Nat) (k : Nat) (j : G) :=
  (P.filter (short U r w k j)).length

variable {U : List G} {P : List V} {r : V → G → Nat} {w z : G → Nat} {k q : Nat}

theorem self_pref {j : G} (hj : j ∈ U) (r w : G → Nat) :
    w j ≤ pref U r w j := by
  have h := term hj (fun x => if r j ≤ r x then w x else 0)
  simpa [pref] using h

theorem pref_total (U : List G) (r w : G → Nat) (j : G) :
    pref U r w j ≤ total U w := by
  apply total_mono
  intro a _
  split <;> omega

theorem pref_le (U : List G) (r : G → Nat) (j : G)
    (h : ∀ x ∈ U, w x ≤ z x) : pref U r w j ≤ pref U r z j := by
  apply total_mono
  intro x hx
  split
  · exact h x hx
  · omega

theorem pref_near (U : List G) (r : G → Nat) (j : G)
    (h : ∀ x ∈ U, w x ≤ z x + 1) : pref U r w j ≤ pref U r z j + U.length := by
  unfold pref
  have le : total U (fun x => if r j ≤ r x then w x else 0) ≤
      total U (fun x => (if r j ≤ r x then z x else 0) + 1) := by
    apply total_mono
    intro x hx
    have := h x hx
    split <;> omega
  simpa only [add_total U (fun x => if r j ≤ r x then z x else 0) (fun _ => 1),
    constant, Nat.mul_one] using le

theorem num_le (P : List V) (U : List G) (r : V → G → Nat) (k : Nat) (j : G)
    (h : ∀ x ∈ U, w x ≤ z x) : num P U r z k j ≤ num P U r w k j := by
  unfold num
  induction P with
  | nil => simp
  | cons v vs ih =>
    have hh := pref_le U (r v) j h
    simp only [List.filter_cons,short,decide_eq_true_eq] at *
    split <;> split <;> first | omega | simp only [List.length_cons]; omega

theorem row_bound (U : List G) (r w : G → Nat) (k : Nat) :
    total U (fun j => if pref U r w j < k then w j else 0) ≤ k := by
  rcases extremal U r (fun j => pref U r w j < k) with h | ⟨a,_,ha,small⟩
  · have le : total U (fun j => if pref U r w j < k then w j else 0) ≤
        total U (fun _ => 0) := by
      apply total_mono
      intro j hj
      simp [h j hj]
    rw [constant,Nat.mul_zero] at le
    omega
  · apply Nat.le_trans _ (Nat.le_of_lt ha)
    apply total_mono
    intro j hj
    split
    · next H => simp [small j hj H]
    · exact Nat.zero_le _

theorem double_count (P : List V) (U : List G) (r : V → G → Nat) (w : G → Nat) (k : Nat) :
    total U (fun j => w j * num P U r w k j) ≤ P.length*k := by
  have h : ∀ j, w j * num P U r w k j =
      total P (fun v => if pref U (r v) w j < k then w j else 0) := by
    intro j
    unfold num
    rw [← as_count, ← factor]
    simp only [short, decide_eq_true_eq]
    congr 1
    funext v
    split <;> simp
  simp only [h]
  rw [exchange U P (fun j v => if pref U (r v) w j < k then w j else 0)]
  rw [← constant P k]
  exact total_mono (fun v _ => row_bound U (r v) w k)

theorem mass_bound (h : ∀ j ∈ U, 0 < w j → q < num P U r w k j) :
    (q+1)*total U w ≤ P.length*k := by
  apply Nat.le_trans _ (double_count P U r w k)
  rw [← factor]
  apply total_mono
  intro j hj
  rw [Nat.mul_comm]
  by_cases pos : 0 < w j
  · exact Nat.mul_le_mul_left _ (h j hj pos)
  · simp [show w j = 0 by omega]

/- A zero boundary coordinate takes precedence. Otherwise any overloaded
coordinate may supply the label. -/
open Classical in
noncomputable def label (P : List V) (U : List G) (r : V → G → Nat)
    (k q : Nat) (z : G → Nat) : Option G :=
  if h : ∃ j ∈ U, z j = 0 then some h.choose
  else if h : ∃ j ∈ U, q < num P U r z k j then some h.choose else none

theorem label_on {j : G} (h : label P U r k q z = some j) :
    j ∈ U ∧ (z j = 0 ∨ q < num P U r z k j) := by
  classical
  unfold label at h
  split at h
  · next he =>
    have eq := Option.some.inj h
    exact eq ▸ ⟨he.choose_spec.1,.inl he.choose_spec.2⟩
  · split at h
    · next he =>
      have eq := Option.some.inj h
      exact eq ▸ ⟨he.choose_spec.1,.inr he.choose_spec.2⟩
    · contradiction

theorem label_off (h : label P U r k q z = none) {j : G} (hj : j ∈ U) :
    0 < z j ∧ num P U r z k j ≤ q := by
  classical
  unfold label at h
  split at h
  · contradiction
  · next zero =>
    split at h
    · contradiction
    · next small =>
      exact ⟨Nat.pos_of_ne_zero (fun h0 => zero ⟨j,hj,h0⟩),
        Nat.le_of_not_gt (fun ht => small ⟨j,hj,ht⟩)⟩

theorem legal (hk : 0 < k) : Cube.Legal k U (label P U r k q) := by
  constructor
  · exact fun _ _ h => (label_on h).1
  · intro z j hj hz h0
    have := (label_off h0 hj).1
    omega
  · intro z j hj he
    obtain ⟨hin,hh⟩ := label_on he
    have eq : num P U r z k j = 0 := by
      unfold num
      rw [List.filter_eq_nil_iff.mpr (by
        intro v _ hv
        have hm := self_pref hin (r v) z
        have hl : pref U (r v) z j < k := of_decide_eq_true hv
        omega)]
      rfl
    omega

/-- Find weights with a prefix guarantee at *any* rational fraction a/b.
Only the elementary parity theorem is required for existence. -/
theorem weights [DecidableEq G] {a b : Nat} (nd : U.Nodup) (nonempty : U ≠ [])
    (hp : q < P.length) (hfrac : a*P.length < b*(q+1)) (r : V → G → Nat) :
    ∃ w : G → Nat, 0 < total U w ∧
      ∀ j ∈ U, (P.filter (fun v => decide (b * pref U (r v) w j < a * total U w))).length ≤ q := by
  let k := b*(q+1)*U.length + U.length + 1
  obtain ⟨z,hz,_,adj⟩ := Cube.discrete
    (legal (P:=P) (r:=r) (q:=q) (k:=k) (by unfold k; omega)) nd
  let w : G → Nat := fun i => z i - 1
  have mass : (q+1)*total U w ≤ P.length*k := by
    apply mass_bound (r:=r)
    intro j hj pos
    obtain ⟨v,hv,hclose,_⟩ := adj j hj
    have bound : ∀ x ∈ U, w x ≤ v x := by
      intro x _
      have := hclose x
      unfold w
      omega
    have hh := (label_on hv).2
    rcases hh with he | he
    · have := bound j hj; omega
    · exact Nat.lt_of_lt_of_le he (num_le P U r k j bound)
  have large : U.length < k := by unfold k; omega
  have near (v : V) (j : G) : pref U (r v) z j ≤ pref U (r v) w j + U.length := by
    apply pref_near
    intro x _
    unfold w
    omega
  have positive : 0 < total U w := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil U nonempty
    have bound := (label_off hz hj).2
    by_cases h : 0 < total U w
    · exact h
    have he : P.filter (short U r z k j) = P := by
      apply List.filter_eq_self.mpr
      intro v _
      have h1 := near v j
      have h2 := pref_total U (r v) w j
      exact decide_eq_true (by omega : pref U (r v) z j < k)
    unfold num at bound
    rw [he] at bound
    omega
  have ratio : a * total U w + b*U.length ≤ b*k := by
    have h1 := Nat.mul_le_mul_left a mass
    have h2 := Nat.mul_le_mul_right k (show a*P.length+1 ≤ b*(q+1) from hfrac)
    have h3 : b*(q+1)*U.length ≤ k := by unfold k; omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
    grind
  refine ⟨w,positive,?_⟩
  intro j hj
  apply Nat.le_trans _ (label_off hz hj).2
  unfold num
  clear hp mass hz adj positive
  induction P with
  | nil => simp
  | cons v vs ih =>
    have h1 := near v j
    have imp : b * pref U (r v) w j < a * total U w → pref U (r v) z j < k := by
      intro small
      have h2 := Nat.mul_le_mul_left b h1
      apply Nat.lt_of_mul_lt_mul_left (a := b)
      rw [Nat.mul_add] at h2
      omega
    have ih' := ih (by simp only [List.length_cons] at hfrac; rw [Nat.mul_add] at hfrac; omega)
    simp only [List.filter_cons,short,decide_eq_true_eq] at ih' ⊢
    split <;> split <;> first | omega | simp only [List.length_cons]; omega

end Walras.Menus.Prefix
