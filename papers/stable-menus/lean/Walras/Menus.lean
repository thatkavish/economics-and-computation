module
public import Std

@[expose] public section

/-!
Menu dynamics with strict rankings represented by positive scores, and score zero for
unacceptable goods. Menus are lists with set semantics. The voter list may contain
repetitions, and a voter can be recorded more than once.
-/

namespace Walras.Menus

variable {G V : Type}

def best (s : G → Nat) : List G → Nat
  | [] => 0
  | x :: xs => max (s x) (best s xs)

theorem best_ge {s : G → Nat} {M : List G} {j : G} (h : j ∈ M) :
    s j ≤ best s M := by
  induction M with
  | nil => simp at h
  | cons x xs ih =>
    simp only [best, List.mem_cons] at *
    rcases h with he | hm
    · subst j; omega
    · have := ih hm; omega

theorem best_mono {s : G → Nat} {M N : List G}
    (h : ∀ j ∈ M, j ∈ N) : best s M ≤ best s N := by
  induction M with
  | nil => simp [best]
  | cons x xs ih =>
    have hx : s x ≤ best s N := best_ge (h x (by simp))
    have hh := ih (fun j hj => h j (by simp [hj]))
    simp only [best]
    omega

def Uses (s : G → Nat) (M : List G) (x : G) : Prop :=
  x ∈ M ∧ 0 < s x ∧ s x = best s M

def Strict (s : G → Nat) : Prop :=
  ∀ x y, 0 < s x → s x = s y → x = y

theorem unique_user_choice {s : G → Nat} {M : List G} {x y : G}
    (hs : Strict s) (hx : Uses s M x) (hy : Uses s M y) : x = y :=
  hs x y hx.2.1 (hx.2.2.trans hy.2.2.symm)

theorem best_attained {s : G → Nat} {M : List G} (h : 0 < best s M) :
    ∃ x, Uses s M x := by
  induction M with
  | nil => simp [best] at h
  | cons x xs ih =>
    simp only [best] at h
    by_cases hh : best s xs ≤ s x
    · exact ⟨x, by simp, by omega, by simp [best, Nat.max_eq_left hh]⟩
    · obtain ⟨y, hmem, hp, he⟩ := ih (by omega)
      exact ⟨y, by simp [hmem], hp, by simp only [best]; omega⟩

/-- Only voters assigned to the removed good can suffer a loss. -/
theorem loss_uses {s : G → Nat} {M N : List G} {x : G}
    (kept : ∀ y ∈ M, y ≠ x → y ∈ N)
    (loss : best s N < best s M) : Uses s M x := by
  obtain ⟨y, hy⟩ := best_attained (s := s) (M := M) (by omega)
  by_cases he : y = x
  · exact he ▸ hy
  · have h : s y ≤ best s N := best_ge (kept y hy.1 he)
    have := hy.2.2
    omega

/-- This conservative count extends the strict-list model to positive ties.
A voter only contributes to x if x is her unique acceptable top good. -/
def Unique (s : G → Nat) (M : List G) (x : G) : Prop :=
  Uses s M x ∧ ∀ y ∈ M, y ≠ x → s y < s x

theorem unique_of_strict {s : G → Nat} {M : List G} {x : G}
    (hs : Strict s) (hu : Uses s M x) : Unique s M x := by
  refine ⟨hu, ?_⟩
  intro y hy hne
  have h1 := best_ge (s := s) hy
  have h2 := hu.2.2
  have h3 : s x ≠ s y := fun eq => hne (hs x y hu.2.1 eq).symm
  omega

theorem loss_unique {s : G → Nat} {M N : List G} {x : G}
    (kept : ∀ y ∈ M, y ≠ x → y ∈ N) (loss : best s N < best s M) :
    Unique s M x := by
  have h := loss_uses kept loss
  refine ⟨h, ?_⟩
  intro y hy hne
  have le := best_ge (s := s) (kept y hy hne)
  have eq := h.2.2
  omega

/-- State d is the menu after d rounds. Round numbers run from 1 to D. -/
def Retained (M : Nat → List G) (del : Nat → G) (D : Nat) : Prop :=
  ∀ d, d < D → ∀ y ∈ M d, y ≠ del (d+1) → y ∈ M (d+1)

/-- A final complaint not present initially is witnessed by a recorded voter.
The voter complains at every state from that loss to termination. -/
theorem last_loss {s : G → Nat} {M : Nat → List G} {del : Nat → G}
    {D : Nat} {j : G} (keep : Retained M del D)
    (initial : s j ≤ best s (M 0)) (final : best s (M D) < s j) :
    ∃ d, d < D ∧ Unique s (M d) (del (d+1)) ∧
      ∀ k, d < k → k ≤ D → best s (M k) < s j := by
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases below : best s (M d) < s j
    · obtain ⟨e, he, hu, hafter⟩ :=
        ih (fun k hk => keep k (by omega)) below
      refine ⟨e, by omega, hu, ?_⟩
      intro k h1 h2
      by_cases far : k ≤ d
      · exact hafter k h1 far
      · have : k = d+1 := by omega
        exact this.symm ▸ final
    · refine ⟨d, by omega, loss_unique (keep d (by omega)) (by omega), ?_⟩
      intro k h1 h2
      have : k = d+1 := by omega
      exact this.symm ▸ final

end Walras.Menus

namespace Walras.Menus

variable {G V : Type}

-- The proof uses classical decidability, so G and V need no instances.
noncomputable def assigned (s : V → G → Nat) (M : List G) (x : G) (v : V) : Bool :=
  by classical exact decide (Unique (s v) M x)

def wants (s : V → G → Nat) (M : List G) (j : G) (v : V) : Bool :=
  decide (best (s v) M < s v j)

def complaints (s : V → G → Nat) (P : List V) (M : List G) (j : G) : Nat :=
  P.countP (wants s M j)

noncomputable def users (s : V → G → Nat) (P : List V) (M : List G) (x : G) : List V :=
  P.filter (assigned s M x)

def Feasible (s : V → G → Nat) (P : List V) (T : Nat) (M : List G) : Prop :=
  ∀ x ∈ M, T < (users s P M x).length

def Stable (s : V → G → Nat) (P : List V) (U : List G)
    (T B : Nat) (M : List G) : Prop :=
  (∀ x ∈ M, x ∈ U) ∧ Feasible s P T M ∧ ∀ j ∈ U, complaints s P M j ≤ B

theorem user_iff {s : V → G → Nat} {M : List G} {x : G} {v : V} :
    assigned s M x v = true ↔ Unique (s v) M x := by
  classical
  simp [assigned]

theorem wants_iff_add {s : V → G → Nat} {M : List G} {j : G} {v : V}
    (strict : Strict (s v)) (absent : j ∉ M) :
    wants s M j v = true ↔ Uses (s v) (j :: M) j := by
  simp only [wants, decide_eq_true_eq, Uses, List.mem_cons, true_or, true_and, best]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨hp, he⟩
    by_cases h : s v j = best (s v) M
    · obtain ⟨y, hy⟩ := best_attained (M := M) (s := s v) (by omega)
      have eq := strict j y hp (h.trans hy.2.2.symm)
      exact False.elim (absent (eq.symm ▸ hy.1))
    · omega

theorem complaints_add_eq {s : V → G → Nat} {P : List V} {M : List G} {j : G}
    (strict : ∀ v ∈ P, Strict (s v)) (absent : j ∉ M) :
    complaints s P M j = (users s P (j :: M) j).length := by
  unfold complaints users
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro v hv
  rw [wants_iff_add (strict v hv) absent, user_iff]
  exact ⟨unique_of_strict (strict v hv), And.left⟩

theorem complaints_mono {s : V → G → Nat} {P : List V} {M N : List G} {j : G}
    (inc : ∀ x ∈ M, x ∈ N) :
    complaints s P N j ≤ complaints s P M j := by
  unfold complaints
  induction P with
  | nil => simp
  | cons v vs ih =>
    have hv := best_mono (s := s v) inc
    simp only [List.countP_cons, wants, decide_eq_true_eq] at *
    split <;> split <;> omega

theorem sum_mono {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Counting lemma for arbitrary overlaps and repeated voters. -/
theorem union_bound {α : Type} {P : List V} {events : List α}
    {f : V → Bool} {e : α → V → Bool}
    (cover : ∀ v ∈ P, f v = true → ∃ i ∈ events, e i v = true) :
    P.countP f ≤ (events.map (fun i => P.countP (e i))).sum := by
  induction P with
  | nil => simp
  | cons v vs ih =>
    have tail := ih (fun w hw => cover w (by simp [hw]))
    rw [List.countP_cons]
    have plus : (events.map (fun i => (v :: vs).countP (e i))).sum =
        (events.map (fun i => vs.countP (e i))).sum +
        events.countP (fun i => e i v) := by
      clear cover ih tail
      induction events with
      | nil => simp
      | cons i is iih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons] at iih ⊢
        omega
    rw [plus]
    split
    · next hv =>
      have pos : 0 < events.countP (fun i => e i v) :=
        List.countP_pos_iff.mpr (cover v (by simp) hv)
      omega
    · omega

noncomputable def records (s : V → G → Nat) (P : List V) (M : Nat → List G) (del : Nat → G)
    (is : List Nat) : List V :=
  is.flatMap (fun i => users s P (M i) (del (i+1)))

def Covers (block : Nat → List Nat) (path : List Nat) (D : Nat) : Prop :=
  (∀ d ∈ path, d < D) ∧ ∀ i, i < D → ∃ d ∈ path, i ∈ block d ∧ i ≤ d

/-- Sum the complaints over blocks on the path. The hypotheses only require a
cover. Neither pairwise disjoint records nor distinct voter identities are used. -/
theorem path_charge {s : V → G → Nat} {P : List V} {M : Nat → List G}
    {del : Nat → G} {D : Nat} {j : G} {block : Nat → List Nat} {path : List Nat}
    (keep : Retained M del D) (hcover : Covers block path D) :
    complaints s P (M D) j ≤ complaints s P (M 0) j +
      (path.map (fun d => complaints s (records s P M del (block d)) (M (d+1)) j)).sum := by
  let e := fun (p : Nat × Nat) (v : V) =>
    wants s (M (p.1+1)) j v && assigned s (M p.2) (del (p.2+1)) v
  let tags : List (Option (Nat × Nat)) := none ::
    path.flatMap (fun d => (block d).map (fun i => some (d,i)))
  let ev := fun (a : Option (Nat × Nat)) => match a with
    | none => wants s (M 0) j
    | some p => e p
  have cov : ∀ v ∈ P, wants s (M D) j v = true → ∃ a ∈ tags, ev a v = true := by
    intro v _ hv
    by_cases init : best (s v) (M 0) < s v j
    · exact ⟨none, by simp [tags], by simp [ev, wants, init]⟩
    have hf : best (s v) (M D) < s v j := of_decide_eq_true hv
    obtain ⟨i, hi, hu, after⟩ := last_loss keep (Nat.le_of_not_gt init) hf
    obtain ⟨d, hd, hin, hle⟩ := hcover.2 i hi
    refine ⟨some (d,i), ?_, ?_⟩
    · apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨i, hin, rfl⟩⟩
    · have ha := after (d+1) (by omega) (hcover.1 d hd)
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ha, user_iff.mpr hu⟩
  have ub := union_bound cov
  have eq : (tags.map (fun a => P.countP (ev a))).sum = complaints s P (M 0) j +
      (path.map (fun d => complaints s (records s P M del (block d)) (M (d+1)) j)).sum := by
    simp only [tags, List.map_cons, List.sum_cons]
    clear hcover cov ub
    induction path with
    | nil => simp [complaints, ev]
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, complaints, records, ev, List.countP_flatMap,
        List.map_map, Function.comp_def, users, List.countP_filter, e] at *
      omega
  rw [eq] at ub
  exact ub

end Walras.Menus

namespace Walras.Menus

variable {G V : Type}

/-- A plan gives a block of zero-based record indices, a seat budget and a
complaint quota (in voter counts) for each round. -/
structure Plan where
  block : Nat → List Nat
  seats : Nat → Nat
  fee : Nat → Nat

def Plan.Online (p : Plan) (H : Nat) : Prop :=
  ∀ d, d < H → ∀ i ∈ p.block d, i ≤ d

def Plan.PathBound (p : Plan) (D B : Nat) : Prop :=
  ∃ path, Covers p.block path D ∧ (path.map p.fee).sum ≤ B

def Plan.Quality (p : Plan) (s : V → G → Nat) (U : List G) (T H : Nat) : Prop :=
  ∀ d, d < H → ∀ W : List V, W.length ≤ (p.block d).length * T →
    ∃ C : List G, (∀ x ∈ C, x ∈ U) ∧ C.length ≤ p.seats d ∧
      ∀ j ∈ U, complaints s W C j ≤ p.fee d

def Plan.spend (p : Plan) (D : Nat) := ((List.range D).map p.seats).sum

theorem Plan.spend_next (p : Plan) (d : Nat) :
    p.spend (d+1) = p.spend d + p.seats d := by
  simp [Plan.spend, List.range_succ]

/-- A deletion is followed by a union with the supplied committee. The length
inequality allows either counting repeated goods or discarding duplicates. -/
structure Step (p : Plan) (s : V → G → Nat) (P : List V) (U : List G) (T : Nat)
    (M : Nat → List G) (del : Nat → G) (d : Nat) : Prop where
  dropped : del (d+1) ∈ M d
  small : (users s P (M d) (del (d+1))).length ≤ T
  repair : ∃ C : List G, (∀ x ∈ C, x ∈ U) ∧ C.length ≤ p.seats d ∧
    (∀ j ∈ U, complaints s (records s P M del (p.block d)) C j ≤ p.fee d) ∧
    (∀ y, y ∈ M (d+1) ↔ (y ∈ M d ∧ y ≠ del (d+1)) ∨ y ∈ C) ∧
    (M (d+1)).length + 1 ≤ (M d).length + C.length

def Run (p : Plan) (s : V → G → Nat) (P : List V) (U : List G) (T : Nat)
    (M : Nat → List G) (del : Nat → G) (D : Nat) : Prop :=
  M 0 = U ∧ ∀ d, d < D → Step p s P U T M del d

variable {p : Plan} {s : V → G → Nat} {P : List V} {U : List G} {T D H B : Nat}
    {M : Nat → List G} {del : Nat → G}

theorem Run.kept (r : Run p s P U T M del D) : Retained M del D := by
  intro d hd y hy hne
  obtain ⟨_, _, _, _, mem, _⟩ := (r.2 d hd).repair
  exact (mem y).mpr (.inl ⟨hy,hne⟩)

theorem Run.length (r : Run p s P U T M del D) :
    (M D).length + D ≤ U.length + p.spend D := by
  induction D with
  | zero => simp [r.1, Plan.spend]
  | succ d ih =>
    have prev := ih ⟨r.1, fun i hi => r.2 i (by omega)⟩
    obtain ⟨C, _, budget, _, _, cost⟩ := (r.2 d (by omega)).repair
    rw [p.spend_next]
    omega

theorem Run.inside (r : Run p s P U T M del D) : ∀ x ∈ M D, x ∈ U := by
  induction D with
  | zero => simp [r.1]
  | succ d ih =>
    have prev := ih ⟨r.1, fun i hi => r.2 i (by omega)⟩
    obtain ⟨C, sub, _, _, mem, _⟩ := (r.2 d (by omega)).repair
    intro x hx
    exact ((mem x).mp hx).elim (fun h => prev x h.1) (sub x)

theorem Run.bound (r : Run p s P U T M del D) (path : p.PathBound D B) :
    ∀ j ∈ U, complaints s P (M D) j ≤ B := by
  intro j hj
  obtain ⟨a, cov, cap⟩ := path
  have zero : complaints s P (M 0) j = 0 := by
    rw [r.1]
    apply List.countP_eq_zero.mpr
    intro v _ hv
    exact Nat.not_lt.mpr (best_ge hj) (of_decide_eq_true hv)
  have pay := path_charge (s := s) (P := P) (j := j) r.kept cov
  rw [zero, Nat.zero_add] at pay
  apply Nat.le_trans pay
  apply Nat.le_trans _ cap
  apply sum_mono
  intro d hd
  obtain ⟨C, _, _, good, mem, _⟩ := (r.2 d (cov.1 d hd)).repair
  exact Nat.le_trans (complaints_mono (fun x hx => (mem x).mpr (.inr hx))) (good j hj)

theorem Run.stable (r : Run p s P U T M del D) (path : p.PathBound D B)
    (stop : Feasible s P T (M D)) : Stable s P U T B (M D) :=
  ⟨r.inside, stop, r.bound path⟩

theorem records_size {is : List Nat}
    (small : ∀ i ∈ is, (users s P (M i) (del (i+1))).length ≤ T) :
    (records s P M del is).length ≤ is.length * T := by
  unfold records
  induction is with
  | nil => simp
  | cons i is ih =>
    have one := small i (by simp)
    have rest := ih (fun j hj => small j (by simp [hj]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem records_congr {is : List Nat} {N : Nat → List G} {drop : Nat → G}
    (agree : ∀ i ∈ is, M i = N i ∧ del (i+1) = drop (i+1)) :
    records s P M del is = records s P N drop is := by
  unfold records
  induction is with
  | nil => rfl
  | cons i is ih =>
    have one := agree i (by simp)
    have rest := ih (fun j hj => agree j (by simp [hj]))
    simp only [List.flatMap_cons, one.1, one.2, rest]

end Walras.Menus

namespace Walras.Menus

variable {G V : Type}
variable {p : Plan} {s : V → G → Nat} {P : List V} {U : List G} {T D H B : Nat}
    {M : Nat → List G} {del : Nat → G}

/-- Extending the arrays to later times cannot invalidate earlier certificates. -/
theorem Run.congr {N : Nat → List G} {drop : Nat → G}
    (r : Run p s P U T M del D) (online : p.Online H) (hd : D ≤ H)
    (menus : ∀ i, i ≤ D → M i = N i) (cuts : ∀ i, i ≤ D → del i = drop i) :
    Run p s P U T N drop D := by
  refine ⟨(menus 0 (by omega)).symm.trans r.1, ?_⟩
  intro d h
  have recEq : records s P M del (p.block d) = records s P N drop (p.block d) := by
    apply records_congr
    intro i hi
    have le := online d (by omega) i hi
    exact ⟨menus i (by omega), cuts (i+1) (by omega)⟩
  have md := menus d (by omega)
  have mn := menus (d+1) (by omega)
  have dd := cuts (d+1) (by omega)
  obtain ⟨dropIn, small, C, inside, paid, qual, mem, size⟩ := r.2 d h
  rw [recEq] at qual
  rw [md, dd] at dropIn small
  rw [md, mn, dd] at mem
  rw [md, mn] at size
  exact ⟨dropIn, small, C, inside, paid, qual, mem, size⟩

theorem weak_of_not_feasible (h : ¬Feasible s P T (M D)) :
    ∃ x ∈ M D, (users s P (M D) x).length ≤ T := by
  classical
  unfold Feasible at h
  apply Classical.byContradiction
  intro hnone
  apply h
  intro x hx
  exact Nat.lt_of_not_ge (fun he => hnone ⟨x, hx, he⟩)

/-- Construct one actual step. Every index in a block is at or before the
current round. This allows using the just-deleted voters before choosing C. -/
theorem Run.advance (r : Run p s P U T M del D) (online : p.Online H)
    (quality : p.Quality s U T H) (hD : D < H) (weak : ¬Feasible s P T (M D)) :
    ∃ N drop, Run p s P U T N drop (D+1) := by
  classical
  obtain ⟨x, hx, hsmall⟩ := weak_of_not_feasible weak
  let drop := fun i => if i = D+1 then x else del i
  have newDrop : drop (D+1) = x := by simp [drop]
  have oldDrop : ∀ i, i ≤ D → del i = drop i := by
    intro i hi
    simp [drop, show i ≠ D+1 by omega]
  have size : (records s P M drop (p.block D)).length ≤ (p.block D).length * T := by
    apply records_size
    intro i hi
    have le := online D hD i hi
    by_cases he : i = D
    · rw [he, newDrop]
      exact hsmall
    · rw [← oldDrop (i+1) (by omega)]
      exact (r.2 i (by omega)).small
  obtain ⟨C, inside, cap, qual⟩ := quality D hD _ size
  let rest := (M D).filter (fun y => decide (y ≠ x))
  let N := fun i => if i = D+1 then rest ++ C else M i
  have newM : N (D+1) = rest ++ C := by simp [N]
  have oldM : ∀ i, i ≤ D → M i = N i := by
    intro i hi
    simp [N, show i ≠ D+1 by omega]
  have prev := r.congr online (Nat.le_of_lt hD) oldM oldDrop
  refine ⟨N, drop, prev.1, ?_⟩
  intro d hd
  by_cases he : d = D
  · subst d
    have recEq : records s P M drop (p.block D) = records s P N drop (p.block D) :=
      records_congr (fun i hi => ⟨oldM i (online D hD i hi), rfl⟩)
    rw [recEq] at qual
    refine ⟨?_, ?_, C, inside, cap, qual, ?_, ?_⟩
    · rw [newDrop, ← oldM D (by omega)]
      exact hx
    · rw [newDrop, ← oldM D (by omega)]
      exact hsmall
    · intro y
      rw [newM, ← oldM D (by omega), newDrop]
      simp [rest]
    · have hlt : rest.length < (M D).length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp⟩
      rw [newM, ← oldM D (by omega), List.length_append]
      omega
  · exact prev.2 d (by omega)

/-- If no feasible run has stopped before D, there is a run of length D.
No oracle for the terminal menu is assumed. -/
theorem reach (online : p.Online H) (quality : p.Quality s U T H)
    (seed : G) (hd : D ≤ H)
    (noStop : ∀ n, n < D → ∀ N drop, Run p s P U T N drop n → ¬Feasible s P T (N n)) :
    ∃ N drop, Run p s P U T N drop D := by
  induction D with
  | zero => exact ⟨fun _ => U, fun _ => seed, rfl, fun d h => by omega⟩
  | succ d ih =>
    obtain ⟨N, drop, r⟩ := ih (by omega) (fun n hn => noStop n (by omega))
    exact r.advance online quality hd (noStop d (by omega) N drop r)

/-- General dynamic repair theorem, in actual voter counts. A committee is
required only for the individual blocks, with no minimum-load requirement. -/
theorem repair (online : p.Online H) (quality : p.Quality s U T H)
    (horizon : U.length + p.spend H < H)
    (paths : ∀ d, d < H → p.PathBound d B) :
    ∃ F, Stable s P U T B F := by
  classical
  cases U with
  | nil => exact ⟨[], by simp [Stable, Feasible]⟩
  | cons x xs =>
    apply Classical.byContradiction
    intro nope
    obtain ⟨N, drop, r⟩ := reach (P := P) online quality x (Nat.le_refl H)
      (fun n hn N drop r feasible => nope ⟨N n, r.stable (paths n hn) feasible⟩)
    have := r.length
    omega

/-- If the total spend can equal the remaining horizon, the last stopping
index must be covered too. In the equality case the menu has become empty. -/
theorem repair_le (online : p.Online H) (quality : p.Quality s U T H)
    (horizon : U.length + p.spend H ≤ H)
    (paths : ∀ d, d ≤ H → p.PathBound d B) :
    ∃ F, Stable s P U T B F := by
  classical
  cases U with
  | nil => exact ⟨[], by simp [Stable, Feasible]⟩
  | cons x xs =>
    apply Classical.byContradiction
    intro nope
    obtain ⟨N, drop, r⟩ := reach (P := P) online quality x (Nat.le_refl H)
      (fun n hn N drop r feasible => nope ⟨N n, r.stable (paths n (by omega)) feasible⟩)
    have bound := r.length
    have empty : N H = [] := List.length_eq_zero_iff.mp (by omega)
    have stop : Feasible s P T (N H) := by simp [empty, Feasible]
    exact nope ⟨N H, r.stable (paths H (by omega)) stop⟩

end Walras.Menus
