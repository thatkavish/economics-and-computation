module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Walras.Menus.Log

@[expose] public section

/-!
# Asymptotic sufficiency for stable menus

The finite inequality (4) gives a single sufficient ratio for each number
of goods, independent of the electorate and the usage quota. Normalize by
the square of the real binary logarithm and take the limit.
-/

namespace Walras.Menus.Analysis
open Filter Topology PublicGoods

/-- The quantity L in §4, computed with integer logarithms. -/
def level (g : ℕ) : ℕ := (g + 1).log2 + 1

/-- The quantity h in §4. -/
def overhead (g : ℕ) : ℕ := (level g).log2 + 1

/-- The sufficient ratio in (4), before integer rounding. -/
noncomputable def logRatio (g : ℕ) : ℝ :=
  4911 / 4000 * ((level g : ℝ) + overhead g) *
    ((level g : ℝ) + 2 * overhead g + 5)

/-- Coefficient of the squared real binary logarithm for g ≥ 2. -/
noncomputable def logCoefficient (g : ℕ) : ℝ :=
  logRatio g / (Real.logb 2 g)^2

private theorem fee_le (g T : ℕ) :
    (logFee g T : ℝ) ≤ logRatio g * T := by
  let L := level g
  let h := overhead g
  let A := 4911 * T * (L+h) * (L+h+h+5)
  have hmul : ((A / 4000 : ℕ) : ℝ) * 4000 ≤ (A : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self A 4000
  calc
    (logFee g T : ℝ) ≤ (A : ℝ) / 4000 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 4000)).mpr hmul
    _ = logRatio g * T := by
      unfold A L h logRatio
      push_cast
      ring

/-- Equation (4) as an all-profile guarantee on the threshold ratio. -/
theorem logRatio_threshold {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (s : V → G → ℕ) (t u : ℕ) (ht : 2 ≤ t) (hu : 0 < u)
    (hr : logRatio U.length ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1)) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
      (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
      ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  apply log_threshold P U s t u ht
  have ht' : 0 < (t : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < t from ht))
  have h : logFee U.length (t - 1) ≤ u - 1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_trans (fee_le _ _)
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub hu, Nat.cast_one]
    exact (le_div_iff₀ ht').mp hr
  omega

private theorem bits_bounds {n : ℕ} (hn : 0 < n) :
    Real.logb 2 n ≤ ((n.log2 + 1 : ℕ) : ℝ) ∧
    ((n.log2 + 1 : ℕ) : ℝ) ≤ Real.logb 2 n + 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.log2_eq_log_two, ← Real.natFloor_logb_natCast, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  exact ⟨(Nat.lt_floor_add_one _).le,
    add_le_add_left (Nat.floor_le (Real.logb_nonneg one_lt_two h)) _⟩

/-- Integer rounding and adding one to the number of goods cost at most two bits. -/
theorem level_bounds {g : ℕ} (hg : 0 < g) :
    Real.logb 2 g ≤ (level g : ℝ) ∧ (level g : ℝ) ≤ Real.logb 2 g + 2 := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨lo, hi⟩ := bits_bounds (Nat.succ_pos g)
  refine ⟨(Real.logb_le_logb_of_le one_lt_two hg' (by simp)).trans lo, hi.trans ?_⟩
  have h : Real.logb 2 (↑(g+1 : ℕ)) ≤ Real.logb 2 (2 * (g : ℝ)) := by
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    exact_mod_cast (show g + 1 ≤ 2 * g by omega)
  rw [Real.logb_mul (by norm_num) hg'.ne', Real.logb_self_eq_one one_lt_two] at h
  linarith

private theorem base_atTop :
    Tendsto (fun g : ℕ => Real.logb 2 g) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

private theorem level_div :
    Tendsto (fun g : ℕ => (level g : ℝ) / Real.logb 2 g) atTop (𝓝 1) := by
  have top : Tendsto (fun g : ℕ => 1 + 2 / Real.logb 2 g) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop base_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · filter_upwards [eventually_gt_atTop 1] with g hg
    have pos := Real.logb_pos (b := 2) one_lt_two (show (1 : ℝ) < g by exact_mod_cast hg)
    exact (one_le_div pos).mpr (level_bounds (by omega : 0 < g)).1
  · filter_upwards [eventually_gt_atTop 1] with g hg
    have pos := Real.logb_pos (b := 2) one_lt_two (show (1 : ℝ) < g by exact_mod_cast hg)
    have h := div_le_div_of_nonneg_right (level_bounds (by omega : 0 < g)).2 pos.le
    rwa [add_div, div_self pos.ne'] at h

private theorem overhead_div_level :
    Tendsto (fun g : ℕ => (overhead g : ℝ) / level g) atTop (𝓝 0) := by
  have levels : Tendsto (fun g : ℕ => (level g : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ base_atTop
    filter_upwards [eventually_gt_atTop 0] with g hg using (level_bounds hg).1
  have small : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero
  have top := (small.comp levels).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop levels)
  rw [zero_add] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact Eventually.of_forall fun _ => by positivity
  · refine Eventually.of_forall fun g => ?_
    have h := (bits_bounds (show 0 < level g from Nat.succ_pos _)).2
    simpa only [overhead, Function.comp_apply, add_div] using
      div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (level g))

private theorem overhead_div :
    Tendsto (fun g : ℕ => (overhead g : ℝ) / Real.logb 2 g) atTop (𝓝 0) := by
  have h := overhead_div_level.mul level_div
  rw [zero_mul] at h
  apply h.congr
  intro g
  have pos : (0 : ℝ) < level g := by exact_mod_cast (show 0 < level g from Nat.succ_pos _)
  rw [← mul_div_assoc, div_mul_cancel₀ _ pos.ne']

/-- Equation (4) gives the asymptotic coefficient 1.22775 in Theorem 1. -/
theorem logCoefficient_tendsto :
    Tendsto logCoefficient atTop (𝓝 (4911 / 4000)) := by
  have h := ((level_div.add overhead_div).mul
    ((level_div.add (overhead_div.const_mul 2)).add
      ((tendsto_const_nhds (x := (5 : ℝ))).div_atTop base_atTop))).const_mul (4911 / 4000)
  simp only [mul_zero, add_zero, mul_one] at h
  apply h.congr
  intro g
  unfold logCoefficient logRatio
  ring

/-- Theorem 1, asymptotic part. The cutoff in the number of goods depends
only on ε, uniformly over all electorates, profiles and quotas. -/
theorem asymptotic_threshold (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ {V G : Type} [DecidableEq G] (P : List V) (U : List G)
      (s : V → G → ℕ) (t u : ℕ), U.length = g → 2 ≤ t → 0 < u →
      (4911 / 4000 + ε) * (Real.logb 2 g)^2 ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) →
      ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
        (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
        ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  filter_upwards [logCoefficient_tendsto.eventually_lt_const (lt_add_of_pos_right _ hε),
    eventually_gt_atTop 1] with g small hg
  intro V G inst P U s t u hlen ht hu hr
  apply logRatio_threshold P U s t u ht hu
  rw [hlen]
  have pos := Real.logb_pos (b := 2) one_lt_two (show (1 : ℝ) < g by exact_mod_cast hg)
  exact ((div_le_iff₀ (pow_pos pos 2)).mp small.le).trans hr

end Walras.Menus.Analysis
