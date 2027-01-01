module
public import StableMenus.Model
public import Mathlib.Data.List.Dedup

@[expose] public section

/-! The set and real-allowance forms of the committee bound in §2, and
the simultaneous quantifiers on the complete profiles in §6. -/

namespace Walras.Menus.Analysis
open PublicGoods
variable {V G : Type}

/-- Removing repeated offers preserves demand, since only membership
in the comparison menu matters. Voter occurrences are kept intact. -/
theorem demand_dedup [DecidableEq G] (r : V → G → ℕ) (A : List V)
    (R : List G) (j : G) : demand r A R.dedup j = demand r A R j := by
  unfold demand
  congr 1
  apply List.filter_congr
  intro v _
  rw [Bool.eq_iff_iff]
  simp only [PublicGoods.wants, Bool.and_eq_true, List.all_eq_true, List.mem_dedup]

/-- Lemma 3, equation (1). The committee is a set represented by a
duplicate-free list. This also applies to a budget of zero places. -/
theorem committee_real [DecidableEq G] (r : V → G → ℕ) (U : List G)
    (A : List V) (k : ℕ) :
    ∃ R : List G, R.Nodup ∧ R ⊆ U ∧ R.length ≤ k ∧
      ∀ j ∈ U, ((k : ℝ) + 1) * demand r A R j ≤ 4911 / 1000 * (A.length : ℝ) := by
  obtain ⟨R, sub, size, bound⟩ := committee_4911 r U A k
  refine ⟨R.dedup, List.nodup_dedup R, fun {_} hx => sub (List.mem_dedup.mp hx),
    (List.dedup_sublist R).length_le.trans size, ?_⟩
  intro j hj
  rw [demand_dedup]
  have h : (1000 : ℝ) * (k + 1 : ℝ) * demand r A R j ≤ 4911 * (A.length : ℝ) := by
    exact_mod_cast bound j hj
  linarith only [h]

/-- Equation (2). A block of d deletions displacing at most T users
each has at most T d records. Its allowance b can be any positive real. -/
theorem committee_block [DecidableEq G] (r : V → G → ℕ) (U : List G)
    (A : List V) (T d : ℕ) (hA : A.length ≤ T * d) (b : ℝ) (hb : 0 < b) :
    let k := ⌊(4911 / 1000 : ℝ) * T * d / b⌋₊
    ∃ R : List G, R.Nodup ∧ R ⊆ U ∧ R.length ≤ k ∧
      ∀ j ∈ U, (demand r A R j : ℝ) ≤ 4911 / 1000 * T * d / (k + 1 : ℝ) ∧
        (4911 / 1000 : ℝ) * T * d / (k + 1 : ℝ) < b := by
  intro k
  obtain ⟨R, nd, sub, size, bound⟩ := committee_real r U A k
  refine ⟨R, nd, sub, size, fun j hj => ?_⟩
  have hk : 0 < (k : ℝ) + 1 := by positivity
  constructor
  · rw [le_div_iff₀ hk, mul_comm]
    apply (bound j hj).trans
    rw [mul_assoc (4911 / 1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by norm_num)
  · rw [div_lt_iff₀ hk, mul_comm b]
    exact (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)

/-- Section 6. For fixed depth and goods count, a *single* complete
strict profile works simultaneously for every replication and all the
specified quota pairs. The profile is chosen before h, t and u. -/
theorem uniform_complete_profile (n g : ℕ) (hg : 3^n ≤ g) :
    ∃ (X Y : Type) (P : List X) (U : List Y) (r : X → Y → ℕ),
      P.length = Lower.mass n ∧ U.length = g ∧ U.Nodup ∧ (∀ y, y ∈ U) ∧
      Lower.strict r ∧ (∀ v y, 0 < r v y) ∧
      ∀ h : ℕ, (Lower.mulVoters P h).length = h * Lower.mass n ∧
        ∀ [DecidableEq Y] (t u : ℕ), h * Lower.cut n < t → u ≤ h * Lower.attack n →
          ¬ ∃ M, Stable (Lower.mulVoters P h) U r t u M := by
  classical
  obtain ⟨X, Y, P, A, v, size, goods, nd, full, strict, _, ob⟩ := Lower.build n
  let b := g - 3^n
  let U := Lower.padGoods A b
  let r := Lower.padRank v b
  let w := Lower.fillRanks U r
  have all' := Lower.pad_full full b
  have ext : Lower.ExtendsRanks r w := Lower.fill_extends all'
  refine ⟨X, Y ⊕ Fin b, P, U, w, size, ?_, Lower.pad_nodup nd b, all',
    Lower.fill_strict all' (Lower.pad_strict strict b), Lower.fill_pos, ?_⟩
  · simp [U, Lower.padGoods, goods, b, Nat.add_sub_cancel' hg]
  · intro h
    refine ⟨by rw [Lower.mul_length, size], ?_⟩
    intro inst t u ht hu
    exact Lower.no_solution_extended (Lower.pad_ob ob b full) ext h ht hu

end Walras.Menus.Analysis
