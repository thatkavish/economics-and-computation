module
public import Walras.Menus.Barrier
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The infinite product in the lower bound

The integer recurrence counts voters and yields an obstruction at every depth.
Its ratios are the partial products. The finite envelope bounds every
finite subproduct, giving convergence by monotonicity and explicit tail bounds.
-/

@[expose] public section
noncomputable section
namespace Walras.Menus.Analysis
open Filter Lower

/-- Use integer exponents so that the negative powers do not truncate to zero. -/
def factor (i : ℕ) : ℝ := 1 + (3 : ℝ) ^ ((1 : ℤ) - (2 : ℤ)^i)

theorem mass_formula (i : ℕ) : mass i = 3 ^ (2^i - 1) := by
  induction i with
  | zero => simp [mass]
  | succ i ih =>
    rw [mass, ih, pow_succ 2]
    have hp : 1 ≤ 2^i := Nat.one_le_two_pow
    rw [show 2^i * 2 - 1 = (2^i - 1) + 1 + (2^i - 1) by omega, pow_add, pow_succ]
    rw [mul_comm 3]

theorem factor_eq (i : ℕ) : factor i = 1 + (mass i : ℝ)⁻¹ := by
  have hp : 1 ≤ 2^i := Nat.one_le_two_pow
  have hexp : (1 : ℤ) - (2 : ℤ)^i = -((2^i - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hp, neg_sub]
    norm_num
  rw [factor, hexp, zpow_neg, zpow_natCast, mass_formula]
  norm_num

theorem one_le_factor (i : ℕ) : 1 ≤ factor i := by
  rw [factor_eq]
  exact le_add_of_nonneg_right (by positivity)

/-- The sum used in the paper's convergence argument is bounded by a geometric series. -/
theorem summable_inverse_mass : Summable fun i => (mass i : ℝ)⁻¹ := by
  have hg := summable_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
  refine hg.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  rw [inv_pow, mass_formula]
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  have hp : i < 2^i := Nat.lt_two_pow_self
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ 2^i - 1 by omega)

theorem ratio_eq_prod (n : ℕ) :
    (attack n : ℝ) / (cut n : ℝ) = ∏ i ∈ Finset.range n, factor i := by
  induction n with
  | zero => simp [cut, attack]
  | succ n ih =>
    have hp : 0 < (mass n : ℝ) := by exact_mod_cast mass_pos n
    rw [Finset.prod_range_succ, ← ih, factor_eq, attack, cut]
    push_cast
    rw [mul_div_mul_comm, add_div, div_self hp.ne', one_div, mul_comm]

private theorem upper_bound (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ) :
    ∏ i ∈ s, factor i ≤
      (attack n : ℝ) * (mass n + 2) / ((cut n : ℝ) * mass n) := by
  obtain ⟨j, hj⟩ := Finset.exists_nat_subset_range s
  have hs : s ⊆ Finset.range (n + j) := hj.trans (Finset.range_mono (by omega))
  apply (Finset.prod_mono_set_of_one_le₀ one_le_factor hs).trans
  dsimp only
  rw [← ratio_eq_prod]
  have hc : 0 < (cut (n+j) : ℝ) := by exact_mod_cast cut_pos (n+j)
  have hd : 0 < (cut n : ℝ) * mass n := by
    exact_mod_cast Nat.mul_pos (cut_pos n) (mass_pos n)
  rw [div_le_div_iff₀ hc hd, mul_comm _ ((cut n : ℝ) * mass n)]
  have h := envelope (a := attack n * (mass n + 2)) (b := cut n * mass n)
    hn (by ring_nf; exact le_rfl) j
  have h' : cut n * mass n * attack (n+j) * mass (n+j)
      ≤ attack n * (mass n + 2) * cut (n+j) * mass (n+j) :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right (mass (n+j)) 2)).trans h
  exact_mod_cast Nat.le_of_mul_le_mul_right h' (mass_pos _)

theorem multipliable_factor : Multipliable factor := by
  have hb : BddAbove (Set.range fun s : Finset ℕ => ∏ i ∈ s, factor i) := by
    refine ⟨(attack 1 : ℝ) * (mass 1 + 2) / ((cut 1 : ℝ) * mass 1), ?_⟩
    rintro _ ⟨s, rfl⟩
    exact upper_bound 1 (by decide) s
  exact ⟨_, tendsto_atTop_ciSup (Finset.prod_mono_set_of_one_le₀ one_le_factor) hb⟩

theorem product_limit :
    Tendsto (fun n : ℕ => (attack n : ℝ) / (cut n : ℝ)) atTop (nhds (∏' i : ℕ, factor i)) := by
  simp_rw [ratio_eq_prod]
  exact multipliable_factor.hasProd.tendsto_prod_nat

/-- Every depth gives a certified, shrinking interval around the limiting obstruction. -/
theorem product_tail_bound (n : ℕ) (hn : 1 ≤ n) :
    (attack n : ℝ) / cut n ≤ ∏' i : ℕ, factor i ∧
    ∏' i : ℕ, factor i ≤
      (attack n : ℝ) * (mass n + 2) / ((cut n : ℝ) * mass n) := by
  constructor
  · rw [ratio_eq_prod]
    exact multipliable_factor.prod_le_tprod_of_nonneg
      (fun i _ => zero_le_one.trans (one_le_factor i)) (fun i _ => one_le_factor i)
  · exact multipliable_factor.tprod_le_of_prod_le (upper_bound n hn)

theorem product_strict :
    (2766696778137641396 : ℝ) / 1000000000000000000 < ∏' i : ℕ, factor i := by
  have h : (lo : ℝ) / den < (attack 6 : ℝ) / (cut 6 : ℝ) := by
    have hc : 0 < (cut 6 : ℝ) := by exact_mod_cast cut_pos 6
    have hd : 0 < (den : ℝ) := by exact_mod_cast (by decide : 0 < den)
    rw [div_lt_div_iff₀ hd hc, mul_comm _ (den : ℝ)]
    exact_mod_cast (enclosed 0).1
  have h' := h.trans_le (product_tail_bound 6 (by decide)).1
  simpa only [lo, den, Nat.cast_ofNat] using h'

/-- The decimal lower bound differs from this product by less than one final unit. -/
theorem product_upper :
    ∏' i : ℕ, factor i < (2766696778137641397 : ℝ) / 1000000000000000000 := by
  apply (product_tail_bound 6 (by decide)).2.trans_lt
  have hd : 0 < (cut 6 : ℝ) * mass 6 := by
    exact_mod_cast Nat.mul_pos (cut_pos 6) (mass_pos 6)
  rw [div_lt_div_iff₀ hd (by positivity)]
  exact_mod_cast (by decide : attack 6 * (mass 6 + 2) * 1000000000000000000 <
    2766696778137641397 * (cut 6 * mass 6))

end Walras.Menus.Analysis
end
