module
public import StableMenus.Theorems
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Walras.Menus.Analysis
open Lower Filter Topology

/-- Ratios forced by the specific quotas t = h T_n + 1 and u = h U_n from §7. -/
noncomputable def failureRatio (n h : ℕ) : ℝ :=
  ((↑(h * attack n) : ℝ) - 1) / ((↑(h * cut n + 1) : ℝ) - 1)

theorem failureRatio_eq (n : ℕ) {h : ℕ} (hh : 0 < h) :
    failureRatio n h = (attack n : ℝ) / cut n - 1 / ((h : ℝ) * cut n) := by
  have hc : (0 : ℝ) < cut n := by exact_mod_cast cut_pos n
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  unfold failureRatio
  push_cast
  rw [add_sub_cancel_right]
  field_simp

/-- The product exactly separates the thresholds these replicated
examples can rule out. This makes no sufficiency claim for other profiles. -/
theorem replication_iff {c : ℝ} :
    (∃ n h : ℕ, 0 < h ∧ c ≤ failureRatio n h) ↔ c < ∏' i : ℕ, factor i := by
  constructor
  · rintro ⟨n,h,hh,hr⟩
    rw [failureRatio_eq n hh] at hr
    have hc : (0 : ℝ) < cut n := by exact_mod_cast cut_pos n
    have hp : (0 : ℝ) < h := by exact_mod_cast hh
    apply lt_of_lt_of_le (lt_of_le_of_lt hr (sub_lt_self _ (by positivity)))
    rw [ratio_eq_prod]
    exact multipliable_factor.prod_le_tprod_of_nonneg
      (fun i _ => zero_le_one.trans (one_le_factor i)) (fun i _ => one_le_factor i)
  · intro hc
    obtain ⟨n,small⟩ := (product_limit.eventually_const_lt hc).exists
    obtain ⟨h,_,hu,ratio⟩ := replication (attack_pos n) (cut_pos n) small
    exact ⟨n,h,Nat.pos_of_mul_pos_right hu,ratio⟩

/-- At any fixed depth, increasing the number of copies approaches the
corresponding finite product. -/
theorem replication_limit (n : ℕ) :
    Tendsto (failureRatio n) atTop (𝓝 ((attack n : ℝ) / cut n)) := by
  have hc : (0 : ℝ) < cut n := by exact_mod_cast cut_pos n
  have top : Tendsto (fun h : ℕ => (h : ℝ) * cut n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  have lim := (tendsto_const_nhds (x := (attack n : ℝ) / cut n)).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop top)
  rw [sub_zero] at lim
  exact lim.congr' ((eventually_gt_atTop 0).mono fun h hh => (failureRatio_eq n hh).symm)

/-- The set in this supremum contains exactly the ratios displayed in §7. -/
def replicatedRatios : Set ℝ := {x | ∃ n h : ℕ, 0 < h ∧ x = failureRatio n h}

theorem replication_supremum :
    IsLUB replicatedRatios (∏' i : ℕ, factor i) ∧
      (∏' i : ℕ, factor i) ∉ replicatedRatios := by
  have strict : ∀ x ∈ replicatedRatios, x < ∏' i : ℕ, factor i := by
    rintro _ ⟨n,h,hh,rfl⟩
    exact replication_iff.mp ⟨n,h,hh,le_rfl⟩
  refine ⟨⟨fun x hx => (strict x hx).le, ?_⟩, fun h => (lt_irrefl _) (strict _ h)⟩
  intro c hc
  by_contra! small
  obtain ⟨n,h,hh,hr⟩ := replication_iff.mpr (show (c + ∏' i : ℕ, factor i) / 2 <
      ∏' i : ℕ, factor i by linarith)
  have := hc (show failureRatio n h ∈ replicatedRatios from ⟨n,h,hh,rfl⟩)
  linarith

end Walras.Menus.Analysis
