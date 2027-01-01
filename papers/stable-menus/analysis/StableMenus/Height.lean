module
public import StableMenus.Model
public import StableMenus.Upper
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 4. The real formula (3) and the integer allowance used by the
finite proof agree after taking the floor. -/
namespace Walras.Menus.Analysis
open Plan

/-- H_n, with the sum indexed from zero. -/
noncomputable def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

theorem harmonicSum_eq (n : ℕ) : harmonicSum n = (harmonic n : ℝ) / fac n := by
  induction n with
  | zero => simp [harmonicSum, harmonic]
  | succ n ih =>
    have h : 0 < (fac n : ℝ) := by exact_mod_cast fac_pos n
    rw [harmonicSum, Finset.sum_range_succ, ← harmonicSum, ih, harmonic, fac]
    push_cast
    field_simp

/-- The closed form obeys the three-term recurrence for the cost of the
left subtree, middle committee and right subtree of a schedule. -/
noncomputable def scheduleCost (n : ℕ) : ℝ := n * (n + harmonicSum n) / 4

theorem scheduleCost_one : scheduleCost 1 = 1 / 2 := by
  norm_num [scheduleCost, harmonicSum, Finset.sum_range_succ]

theorem scheduleCost_succ (n : ℕ) (hn : 0 < n) :
    scheduleCost (n + 1) =
      scheduleCost n / 2 + (n + 2 : ℝ) / 4 + (n + 2 : ℝ) / (2 * n) * scheduleCost n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [scheduleCost, harmonicSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- B_n from equation (3). T is the usage threshold minus one. -/
noncomputable def heightBound (g T n : ℕ) : ℝ :=
  (4911 / 4000 : ℝ) * T * (2^n / (2^n - 1 - g)) * n * (n + harmonicSum n)

theorem heightBound_eq {g n : ℕ} (T : ℕ) (hg : g + 1 < 2^n) :
    heightBound g T n = (numerator (4911 * T) n : ℝ) / (denominator g n * 1000 : ℕ) := by
  have hf : 0 < (fac n : ℝ) := by exact_mod_cast fac_pos n
  have hslots : g < slots n := by unfold slots; omega
  have hd : 0 < (2 : ℝ)^n - 1 - g := by
    have h : (g : ℝ) + 1 < 2^n := by exact_mod_cast hg
    linarith
  rw [heightBound, harmonicSum_eq, numerator, denominator]
  simp only [Nat.cast_mul, Nat.cast_sub hslots.le]
  rw [slots, Nat.cast_sub (by omega : 1 ≤ (2 : ℕ)^n)]
  push_cast
  field_simp
  ring

private theorem floor_ratio (a b : ℕ) (hb : 0 < b) : ⌊(a : ℝ) / b⌋₊ = a / b := by
  have h : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ a hb

/-- The two integer divisions in the finite proof give the exact floor. -/
theorem heightBound_floor {g n : ℕ} (T : ℕ) (hg : g + 1 < 2^n) :
    ⌊heightBound g T n⌋₊ = sharpFee g T n := by
  have hd := den_pos (g := g) (n := n) (by unfold slots; omega)
  rw [heightBound_eq T hg, sharpFee, optimizedFee, Nat.div_div_eq_div_mul]
  exact floor_ratio _ _ (by omega)

/-- Stability under the real height bound as stated in (3). -/
theorem height_threshold {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (r : V → G → ℕ) (t u n : ℕ) (ht : 2 ≤ t) (hg : U.length + 1 < 2^n)
    (hu : ⌊heightBound U.length (t - 1) n⌋₊ < u) :
    ∃ M, Stable P U r t u M := by
  rw [heightBound_floor _ hg] at hu
  exact sharp_threshold P U r t u n ht (by omega) hu

/-- The scale example in §4, with g = 2^20, t = 2 and n = 23. -/
theorem height_example :
    862 < heightBound (2^20) 1 23 ∧ heightBound (2^20) 1 23 < 863 := by
  rw [heightBound_eq 1 (show 2^20 + 1 < (2 : ℕ)^23 by decide)]
  have h : (0 : ℝ) < ↑(denominator (2^20) 23 * 1000) := by
    exact_mod_cast (show 0 < denominator (2^20) 23 * 1000 by decide)
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  exact_mod_cast (show 862 * (denominator (2^20) 23 * 1000) < numerator (4911 * 1) 23 ∧
    numerator (4911 * 1) 23 < 863 * (denominator (2^20) 23 * 1000) by decide)

/-- Both real inequalities in (4) hold before rounding, for every g. -/
theorem height_log_bound (g T : ℕ) :
    let L := level g
    let h := overhead g
    let n := L + h
    let bound : ℝ := 4911 / 4000 * T * n * (n + h + 1 : ℝ) * (1 + 1 / (L : ℝ))
    g + 1 < 2^n ∧ heightBound g T n ≤ bound ∧ bound ≤ logRatio g * T := by
  intro L h n bound
  have hL : 0 < L := Nat.succ_pos _
  have hLT : g + 1 < 2^L := Nat.lt_log2_self
  have hhT : L < 2^h := Nat.lt_log2_self
  have hhL : h ≤ L := (Nat.log2_lt hL.ne').mpr Nat.lt_two_pow_self
  have hn : n < 2^(h+1) := by unfold n; rw [Nat.pow_succ]; omega
  have hg : g + 1 < 2^n := hLT.trans_le (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  have hN : (0 : ℝ) < L := by exact_mod_cast hL
  have hw : (2 : ℝ)^n / (2^n - 1 - g) ≤ 1 + 1 / (L : ℝ) := by
    have hw' : (g + 1) * (L + 1) ≤ 2^n := by
      unfold n
      rw [Nat.pow_add]
      exact Nat.mul_le_mul hLT.le hhT
    have hw'' : ((g : ℝ) + 1) * (L + 1) ≤ (2 : ℝ)^n := by exact_mod_cast hw'
    have hpos : 0 < (2 : ℝ)^n - 1 - g := by
      have hgr : (g : ℝ) + 1 < 2^n := by exact_mod_cast hg
      linarith only [hgr]
    rw [div_le_iff₀ hpos]
    field_simp
    linarith only [hw'']
  have hr : harmonicSum n ≤ (h : ℝ) + 1 := by
    rw [harmonicSum_eq, div_le_iff₀ (by exact_mod_cast fac_pos n : 0 < (fac n : ℝ))]
    exact_mod_cast harm_dyadic hn
  have hk : ((n : ℝ) + h + 1) * (1 + 1 / (L : ℝ)) ≤ (L : ℝ) + 2 * h + 5 := by
    have hh : (h : ℝ) ≤ L := by exact_mod_cast hhL
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    unfold n
    push_cast
    field_simp
    linarith only [hh, hl]
  refine ⟨hg, ?_, ?_⟩
  · calc
      heightBound g T n ≤
          (4911 / 4000 : ℝ) * T * (1 + 1 / (L : ℝ)) * n * (n + ((h : ℝ) + 1)) := by
            unfold heightBound
            have hpos : 0 ≤ harmonicSum n := by rw [harmonicSum_eq]; positivity
            gcongr
      _ = bound := by unfold bound; ring
  · calc
      bound = (4911 / 4000 : ℝ) * T * n *
          (((n : ℝ) + h + 1) * (1 + 1 / (L : ℝ))) := by unfold bound; ring
      _ ≤ (4911 / 4000 : ℝ) * T * n * ((L : ℝ) + 2 * h + 5) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ = logRatio g * T := by unfold n L h logRatio; push_cast; ring

/-- Each of the first n reciprocals exceeds the next one. -/
theorem harmonic_average_decreases (n : ℕ) (hn : 0 < n) :
    harmonicSum (n + 1) / (n + 1 : ℝ) < harmonicSum n / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : (n : ℝ) * (1 / ((n : ℝ) + 1)) < harmonicSum n := by
    unfold harmonicSum
    have hs : (∑ _i ∈ Finset.range n, (1 / ((n : ℝ) + 1))) <
        ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      intro i hi
      apply one_div_lt_one_div_of_lt (by positivity)
      exact add_lt_add_left (by exact_mod_cast Finset.mem_range.mp hi) 1
    simpa using hs
  rw [div_lt_div_iff₀ (by positivity) hn', harmonicSum, Finset.sum_range_succ, ← harmonicSum]
  linarith only [h]

theorem harmonic_average_ten : harmonicSum 10 / 10 < 2929 / 10000 := by
  norm_num [harmonicSum, Finset.sum_range_succ]

/-- The unrounded uniform estimate for the large-K branch of Theorem 1.
This holds for any eligible K, including the bit length of 2g. -/
theorem height_uniform_bound {g K T : ℕ} (hk : 9 ≤ K) (hg : 2*g < 2^K) (ht : 0 < T) :
    heightBound g T (K+1) / ((K : ℝ)^2 * T) ≤
        4911 / 4000 * (4 / 3) * (10 / 9)^2 * (12929 / 10000) ∧
    (4911 : ℝ) / 4000 * (4 / 3) * (10 / 9)^2 * (12929 / 10000) < 2613 / 1000 := by
  let n := K + 1
  have hk' : 9 ≤ (K : ℝ) := by exact_mod_cast hk
  have hw : (2 : ℝ)^n / (2^n - 1 - g) ≤ 4 / 3 := by
    have he : 4 * (g + 1) ≤ 2^n := by
      unfold n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      rw [Nat.pow_succ] at hg
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    have he' : 4 * ((g : ℝ) + 1) ≤ (2 : ℝ)^n := by exact_mod_cast he
    have hd : 0 < (2 : ℝ)^n - 1 - g := by linarith [Nat.cast_nonneg (α := ℝ) g]
    rw [div_le_div_iff₀ hd (by norm_num)]
    linarith only [he']
  have ha : (n : ℝ) + harmonicSum n ≤ 12929 / 10000 * n := by
    have hh : 10000 * (harmonic n : ℝ) ≤ 2929 * n * fac n := by
      exact_mod_cast harmonic_ratio n (by unfold n; omega)
    have hp : 0 < (fac n : ℝ) := by exact_mod_cast fac_pos n
    rw [harmonicSum_eq]
    field_simp
    linarith only [hh]
  have hn : (n : ℝ) ≤ 10 / 9 * K := by unfold n; push_cast; linarith only [hk']
  have hb := ha.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hpos : 0 ≤ harmonicSum n := by rw [harmonicSum_eq]; positivity
  have hk0 : 0 < K := by omega
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, by norm_num⟩
  calc
    heightBound g T n ≤ (4911 / 4000 : ℝ) * T * (4 / 3) *
        (10 / 9 * K) * (12929 / 10000 * (10 / 9 * K)) := by
      unfold heightBound
      gcongr
    _ = _ := by ring

end Walras.Menus.Analysis
