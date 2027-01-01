module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The real estimates in §5 of *Stable Menus of Public Goods*. The finite
committee theorem also has an independent integer proof of the decay bound. -/
namespace Walras.Menus.Analysis

/-- Apply the rational upper bound for exp at 2x/(2−x). -/
theorem log_one_sub_bound {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Real.log (1 - x) ≤ -(2 * x / (2 - x)) := by
  have hx1 : 0 < 1 - x := by linarith
  have hx2 : 0 < 2 - x := by linarith
  have hy : 2 * x / (2 - x) < 2 := (div_lt_iff₀ hx2).2 (by linarith)
  rw [le_neg, ← Real.log_inv, Real.le_log_iff_exp_le (inv_pos.mpr hx1)]
  apply (Real.exp_le_two_add_div_two_sub (by positivity) hy).trans
  apply le_of_eq
  rw [div_eq_iff (sub_pos.mpr hy).ne']
  field_simp
  ring

/-- The degree-eleven Taylor sum used to bound the greedy residual. -/
theorem taylor_certificate :
    (1000000 : ℝ) / 82089 <
      ∑ i ∈ Finset.range 12, (5 / 2 : ℝ)^i / i.factorial := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_neg_five_halves : Real.exp (-(5 / 2)) < 82089 / 1000000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), inv_div]
  exact taylor_certificate.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 12)

/-- At least two greedy steps suffice for the analytic estimate. In the
committee recursion ℓ = ⌊5(k+1)/7⌋ is at least three for k ≥ 4. -/
theorem committee_residual {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 - 5 / (2 * (ℓ : ℝ) + 2))^ℓ ≤ Real.exp (-(10 * ℓ / (4 * ℓ - 1))) ∧
    Real.exp (-(10 * ℓ / (4 * ℓ - 1))) < Real.exp (-(5 / 2)) ∧
    Real.exp (-(5 / 2)) < 82089 / 1000000 := by
  have hl : 2 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hd : 0 < 4 * (ℓ : ℝ) - 1 := by linarith
  let α : ℝ := 5 / (2 * (ℓ : ℝ) + 2)
  have ha : 0 < α := by unfold α; positivity
  have hb : α < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * (ℓ : ℝ) + 2)).2 (by linarith)
  refine ⟨?_, ?_, exp_neg_five_halves⟩
  · calc
      (1 - α)^ℓ = Real.exp (ℓ * Real.log (1 - α)) := by
        rw [Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hb)]
      _ ≤ Real.exp (ℓ * -(2 * α / (2 - α))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_one_sub_bound ha hb) (by positivity))
      _ = _ := by
        congr 1
        have hp : 0 < 2 - α := by linarith
        rw [mul_neg, mul_div_assoc', neg_inj, div_eq_div_iff hp.ne' hd.ne']
        unfold α
        field_simp
        ring
  · rw [Real.exp_lt_exp, neg_lt_neg_iff, lt_div_iff₀ hd]
    linarith

/-- The final coefficient is strictly smaller than C = 4911/1000. -/
theorem committee_constant :
    (7 : ℝ) / 2 * (1 + 82089 / 1000000 * (4911 / 1000)) =
      49109867765 / 10000000000 ∧
    (49109867765 : ℝ) / 10000000000 < 4911 / 1000 := by
  norm_num

/-- Substituting the actual rounded greedy budget into the recurrence
closes the induction with a strict margin, uniformly in k. -/
theorem committee_rounding {k : ℕ} (hk : 4 ≤ k) :
    let ℓ := 5 * (k + 1) / 7
    let α : ℝ := 5 / (2 * ℓ + 2)
    (k + 1 : ℝ) * (α + (1 - α)^ℓ * (4911 / 1000) / ((k - ℓ : ℕ) + 1 : ℝ)) <
      4911 / 1000 := by
  intro ℓ α
  have hℓ : 2 ≤ ℓ := by unfold ℓ; omega
  have hg : 5 * ((k : ℝ) + 1) ≤ 7 * ((ℓ : ℝ) + 1) := by
    exact_mod_cast (show 5 * (k + 1) ≤ 7 * (ℓ + 1) by unfold ℓ; omega)
  have hr : 2 * ((k : ℝ) + 1) ≤ 7 * ((k - ℓ : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show 2 * (k + 1) ≤ 7 * (k - ℓ + 1) by unfold ℓ; omega)
  obtain ⟨h₁, h₂, h₃⟩ := committee_residual hℓ
  have ha : (k + 1 : ℝ) * α ≤ 7 / 2 := by
    unfold α
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hg]
  have hb : ((k : ℝ) + 1) / ((k - ℓ : ℕ) + 1 : ℝ) ≤ 7 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hr]
  have hc : (1 - α)^ℓ ≤ 82089 / 1000000 := h₁.trans (h₂.trans h₃).le
  calc
    _ = (k + 1 : ℝ) * α +
        ((1 - α)^ℓ * ((k + 1 : ℝ) / ((k - ℓ : ℕ) + 1 : ℝ))) * (4911 / 1000) := by ring
    _ ≤ 7 / 2 + (82089 / 1000000 * (7 / 2)) * (4911 / 1000) :=
      add_le_add ha (mul_le_mul_of_nonneg_right
        (mul_le_mul hc hb (by positivity) (by norm_num)) (by norm_num))
    _ = 7 / 2 * (1 + 82089 / 1000000 * (4911 / 1000)) := by ring
    _ < _ := committee_constant.1.trans_lt committee_constant.2

end Walras.Menus.Analysis
