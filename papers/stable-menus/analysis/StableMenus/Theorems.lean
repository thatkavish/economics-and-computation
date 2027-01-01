module
public import StableMenus.Model
public import StableMenus.Product
public import StableMenus.Upper

@[expose] public section
namespace Walras.Menus.Analysis
open Filter

/-- Theorem 1, uniform part, with the real binary logarithm and an explicit floor.
This also covers arbitrary scores with unique-winner counting. -/
theorem uniform_real {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (r : V → G → ℕ) (t u : ℕ) (ht : 2 ≤ t)
    (hu : let K := 1 + ⌊Real.logb 2 (2 * (U.length : ℝ))⌋₊
          ⌊(2613 / 1000 : ℝ) * (K : ℝ)^2 * ((t : ℝ) - 1)⌋₊ < u) :
    ∃ M, Stable P U r t u M := by
  have hk : 1 + ⌊Real.logb 2 (2 * (U.length : ℝ))⌋₊ = (2 * U.length).log2 + 1 := by
    rw [Nat.log2_eq_log_two, ← Real.natFloor_logb_natCast]
    push_cast
    exact Nat.add_comm _ _
  dsimp only at hu
  rw [hk] at hu
  have hp : 0 ≤ (t : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ t by omega))
  have h := (Nat.floor_lt (by positivity)).mp hu
  refine uniform_threshold P U r t u ht ((Nat.div_lt_iff_lt_mul (by decide)).mpr ?_)
  have hx : 2613 * (((2 * U.length).log2 + 1 : ℕ) : ℝ)^2 * (↑(t-1) : ℝ) <
      (u : ℝ) * 1000 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    linarith
  exact_mod_cast hx

/-- Convergence and both decimal endpoints are independent of the existence
of a universal constant. -/
theorem product_bounds :
    Multipliable factor ∧
    (2766696778137641396 : ℝ) / 1000000000000000000 < (∏' i : ℕ, factor i) ∧
    (∏' i : ℕ, factor i) < (2766696778137641397 : ℝ) / 1000000000000000000 :=
  ⟨multipliable_factor, product_strict, product_upper⟩

/-- Theorem 2. Both the product and the universal threshold live in ℝ.
Convergence and the strict decimal inequality hold unconditionally. -/
theorem product_barrier {c : ℝ} (h : RealGuarantee c) :
    (∏' i : ℕ, factor i) ≤ c ∧
    (2766696778137641396 : ℝ) / 1000000000000000000 < ∏' i : ℕ, factor i :=
  ⟨le_of_tendsto product_limit (Eventually.of_forall (necessary_real h)), product_strict⟩

/-- Every smaller real threshold admits a finite complete profile and
integer quotas that fail. -/
theorem counterexample_below {c : ℝ} (hc : c < ∏' i : ℕ, factor i) :
    ∃ (X Y : Type) (P : List X) (U : List Y) (r : X → Y → ℕ) (t u : ℕ),
      0 < U.length ∧ U.Nodup ∧ (∀ y, y ∈ U) ∧
      Lower.strict r ∧ (∀ v y, 0 < r v y) ∧ 2 ≤ t ∧ 0 < u ∧
      c ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) ∧
      ∀ [DecidableEq Y], ¬ ∃ M, Stable P U r t u M := by
  obtain ⟨n,small⟩ := (product_limit.eventually_const_lt hc).exists
  obtain ⟨X,Y,P,U,r,k,t,u,_,_,size,nd,full,strict,pos,ht,hu,ratio,bad⟩ :=
    obstruction n small
  exact ⟨X,Y,P,U,r,t,u,by rw [size]; exact Nat.pow_pos (by decide),
    nd,full,strict,pos,ht,hu,ratio,bad⟩

end Walras.Menus.Analysis
