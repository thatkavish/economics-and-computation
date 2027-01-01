module
public import StableMenus.Model
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 3. Record indices and block endpoints start at zero, so the
committee for block d has joined the menu at state d+1. -/
namespace Walras.Menus.Analysis
open Plan PublicGoods

private theorem sum_cost {a : ℕ → ℕ} {b : ℕ → ℝ} {path : List ℕ}
    (h : ∀ d ∈ path, (a d : ℝ) ≤ b d) :
    ((path.map a).sum : ℝ) ≤ (path.map b).sum := by
  induction path with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (h d (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- Lemma 4. Start with every good in U. Between successive states only
the recorded deletion can disappear. Every covered block has a committee
present at its end and satisfying (2). Allowances may be arbitrary reals,
and the cover need not partition the prefix. -/
theorem last_loss_real {V G : Type} (r : V → G → ℕ) (P : List V) (U : List G)
    (M : ℕ → List G) (del : ℕ → G) (D : ℕ)
    (block : ℕ → List ℕ) (path : List ℕ) (R : ℕ → List G)
    (b : ℕ → ℝ) (B : ℝ)
    (initial : M 0 = U) (keep : Retained M del D)
    (cover : Covers block path D) (hB : 0 < B)
    (budget : (path.map b).sum ≤ B)
    (added : ∀ d ∈ path, R d ⊆ M (d+1))
    (localBound : ∀ d ∈ path, ∀ j ∈ U,
      (demand r (records r P M del (block d)) (R d) j : ℝ) < b d) :
    ∀ j ∈ U, demand r P (M D) j ≤ ⌊B⌋₊ := by
  intro j hj
  have zero : complaints r P (M 0) j = 0 := by
    rw [initial]
    apply List.countP_eq_zero.mpr
    intro v _ hv
    exact Nat.not_lt.mpr (best_ge hj) (of_decide_eq_true hv)
  have charge := path_charge (s := r) (P := P) (j := j) keep cover
  rw [zero, Nat.zero_add] at charge
  rw [← same_count]
  apply (Nat.le_floor_iff hB.le).mpr
  refine (Nat.cast_le.mpr charge).trans (le_trans (sum_cost ?_) budget)
  intro d hd
  have h := localBound d hd j hj
  rw [← same_count] at h
  exact (Nat.cast_le.mpr (complaints_mono (fun _ hy => added d hd hy))).trans h.le

/-- A parent of height n+1 splits its allowance between its middle block
and the right schedule. The left schedule separately receives the full B. -/
theorem allowance_split (B : ℝ) (n : ℕ) :
    2 * B / (n + 2) + n * B / (n + 2) = B := by
  field_simp
  ring

/-- Only the block field of the core plan is used here. -/
def scheduleShape : ℕ → Plan
  | 0 => Plan.empty
  | n+1 => Plan.join (scheduleShape n) (scheduleShape n) (slots n) 0 0

/-- The seven intervals printed above the diagram, with one-based indices. -/
theorem height_three_blocks :
    (List.range 7).map (fun d => ((scheduleShape 3).block d).map Nat.succ) =
      [[1], [1,2], [3], [1,2,3,4], [5], [5,6], [7]] := by decide

private theorem covers_of_finite {D : ℕ} {block : ℕ → List ℕ} {path : List ℕ}
    (h : (∀ d ∈ path, d < D) ∧
      ∀ i : Fin D, ∃ d ∈ path, i.val ∈ block d ∧ i.val ≤ d) : Covers block path D :=
  ⟨h.1, fun i hi => h.2 ⟨i, hi⟩⟩

/-- The three covers in the diagram. Path entries are zero-based block endpoints. -/
theorem height_three_covers :
    Covers (scheduleShape 3).block [1,2] 3 ∧
    Covers (scheduleShape 3).block [3] 4 ∧
    Covers (scheduleShape 3).block [3,5] 6 :=
  ⟨covers_of_finite (by decide), covers_of_finite (by decide), covers_of_finite (by decide)⟩

/-- The allowance of each block according to the recursive split in §3. -/
noncomputable def allowance : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | n+1, B, d =>
    if d < slots n then allowance n B d
    else if d = slots n then 2 * B / (n + 2)
    else allowance n (n * B / (n + 2)) (d - (slots n + 1))

/-- The diagram's three covers cost B, B/2 and 5B/6, respectively. -/
theorem height_three_costs (B : ℝ) :
    ([1,2].map (allowance 3 B)).sum = B ∧
    ([3].map (allowance 3 B)).sum = B / 2 ∧
    ([3,5].map (allowance 3 B)).sum = 5 * B / 6 := by
  norm_num [allowance, slots]
  exact ⟨by ring, by ring, by ring⟩

/-- Every prefix has a completed cover within the original real allowance. -/
theorem schedule_cover (n D : ℕ) (hD : D ≤ slots n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ path, Covers (scheduleShape n).block path D ∧ (path.map (allowance n B)).sum ≤ B := by
  induction n generalizing B D with
  | zero =>
    have : D = 0 := by simpa [slots] using hD
    exact ⟨[], ⟨by simp, fun i hi => by omega⟩, by simpa using hB⟩
  | succ n ih =>
    rw [slots_next] at hD
    by_cases early : D ≤ slots n
    · obtain ⟨path, cov, cost⟩ := ih D early B hB
      have lt : ∀ d ∈ path, d < slots n := fun d hd => lt_of_lt_of_le (cov.1 d hd) early
      refine ⟨path, ⟨cov.1, ?_⟩, ?_⟩
      · intro i hi
        obtain ⟨d, hd, mem, le⟩ := cov.2 i hi
        refine ⟨d, hd, ?_, le⟩
        rw [scheduleShape, (join_left (lt d hd)).1]
        exact mem
      · have eq : path.map (allowance (n+1) B) = path.map (allowance n B) :=
          List.map_congr_left (fun d hd => by rw [allowance, ite_eq_left (lt d hd)])
        rwa [eq]
    · let R : ℝ := n * B / (n + 2)
      let m := slots n
      obtain ⟨path, cov, cost⟩ := ih (D - (m+1)) (by unfold m; omega) R (by unfold R; positivity)
      have shift (i : ℕ) : allowance (n+1) B (m+1+i) = allowance n R i := by
        rw [allowance, ite_eq_right (by unfold m; omega), ite_eq_right (by unfold m; omega)]
        simp [m, R]
      refine ⟨m :: path.map (fun d => m+1+d), ⟨?_, ?_⟩, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hs
        · unfold m; omega
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
        have := cov.1 a ha
        unfold m at *
        omega
      · intro i hi
        by_cases before : i ≤ m
        · refine ⟨m, by simp, ?_, before⟩
          simpa [scheduleShape, join, m] using (show i < slots n + 1 by unfold m at before; omega)
        obtain ⟨a, ha, mem, le⟩ := cov.2 (i - (m+1)) (by omega)
        refine ⟨m+1+a, List.mem_cons_of_mem m (List.mem_map.mpr ⟨a, ha, rfl⟩), ?_, by omega⟩
        rw [scheduleShape, (join_right a).1]
        exact List.mem_map.mpr ⟨_, mem, by unfold m; unfold m at before; omega⟩
      · have mid : allowance (n+1) B m = 2 * B / (n + 2) := by simp [allowance, m]
        rw [List.map_cons, List.sum_cons, mid, List.map_map, show
          allowance (n+1) B ∘ (fun d => m+1+d) = allowance n R from funext shift]
        exact (add_le_add le_rfl cost).trans_eq (allowance_split B n)

end Walras.Menus.Analysis
