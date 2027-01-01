module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Stable Menus of Public Goods — independent real statements

These specifications import no part of the solution. Every proof hole
is a comparison target. See StableMenus.lean for the proved declarations.
Give each listed good a distinct positive score, with larger scores preferred.
Zero means unacceptable. The two upper bounds in Theorem 1 also allow ties under strict
winner counting. In the paper U lists the goods exactly once.
-/
@[expose] public section
namespace Walras.PublicGoods
variable {V G : Type}

def wants (r : V → G → ℕ) (M : List G) (j : G) (v : V) : Bool :=
  decide (0 < r v j) && M.all (fun x => decide (r v x < r v j))

def demand (r : V → G → ℕ) (vs : List V) (M : List G) (j : G) : ℕ :=
  (vs.filter (wants r M j)).length
end Walras.PublicGoods

namespace Walras.Menus
open PublicGoods Filter

def Lower.strict {G V : Type} (r : V → G → ℕ) : Prop :=
  ∀ v x y, 0 < r v x → r v x = r v y → x = y

namespace Analysis

/-- At least t current users per offer. Fewer than u users per new entrant. -/
def Stable {V G : Type} [DecidableEq G] (P : List V) (U : List G) (r : V → G → ℕ)
    (t u : ℕ) (M : List G) : Prop :=
  M.Nodup ∧ M ⊆ U ∧
  (∀ x ∈ M, t ≤ demand r P (M.erase x) x) ∧
  (∀ j ∈ U, j ∉ M → demand r P M j < u)

/-- Theorem 1, finite uniform bound. -/
theorem uniform_real {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (r : V → G → ℕ) (t u : ℕ) (ht : 2 ≤ t)
    (hu : let K := 1 + ⌊Real.logb 2 (2 * (U.length : ℝ))⌋₊
          ⌊(2613 / 1000 : ℝ) * (K : ℝ)^2 * ((t : ℝ) - 1)⌋₊ < u) :
    ∃ M, Stable P U r t u M := by
  sorry

/-- Theorem 1, asymptotic bound. The cutoff depends only on ε. -/
theorem asymptotic_threshold (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ {V G : Type} [DecidableEq G] (P : List V) (U : List G)
      (s : V → G → ℕ) (t u : ℕ), U.length = g → 2 ≤ t → 0 < u →
      (4911 / 4000 + ε) * (Real.logb 2 g)^2 ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) →
      ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
        (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
        ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  sorry

/-- Complete, strictly ranked profiles on every nonempty finite goods set. -/
def RealGuarantee (c : ℝ) : Prop :=
  ∀ {X Y : Type} [DecidableEq Y] (P : List X) (U : List Y) (r : X → Y → ℕ),
    0 < U.length → U.Nodup → (∀ y, y ∈ U) →
    Lower.strict r → (∀ v y, 0 < r v y) →
    ∀ t u : ℕ, 2 ≤ t → 0 < u →
      c ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) → ∃ M, Stable P U r t u M

noncomputable def factor (i : ℕ) : ℝ := 1 + (3 : ℝ) ^ ((1 : ℤ) - (2 : ℤ)^i)

/-- Unconditional convergence and strict decimal bounds. -/
theorem product_bounds :
    Multipliable factor ∧
    (2766696778137641396 : ℝ) / 1000000000000000000 < (∏' i : ℕ, factor i) ∧
    (∏' i : ℕ, factor i) < (2766696778137641397 : ℝ) / 1000000000000000000 := by
  sorry

/-- Theorem 2 for every real c. -/
theorem product_barrier {c : ℝ} (h : RealGuarantee c) :
    (∏' i : ℕ, factor i) ≤ c ∧
    (2766696778137641396 : ℝ) / 1000000000000000000 < ∏' i : ℕ, factor i := by
  sorry

/-- Finite witnesses for every real threshold below the product. -/
theorem counterexample_below {c : ℝ} (hc : c < ∏' i : ℕ, factor i) :
    ∃ (X Y : Type) (P : List X) (U : List Y) (r : X → Y → ℕ) (t u : ℕ),
      0 < U.length ∧ U.Nodup ∧ (∀ y, y ∈ U) ∧
      Lower.strict r ∧ (∀ v y, 0 < r v y) ∧ 2 ≤ t ∧ 0 < u ∧
      c ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) ∧
      ∀ [DecidableEq Y], ¬ ∃ M, Stable P U r t u M := by
  sorry

/-- One committee and pruning, using the k-denominator estimate for k > 0.
Taking k of order √g gives the square-root comparison for strict rankings. -/
theorem committee_comparison {G V : Type} [DecidableEq G]
    (P : List V) (U : List G) (nd : U.Nodup) (r : V → G → ℕ)
    (hs : Lower.strict r) (t u k : ℕ) (ht : 2 ≤ t) (hk : 0 < k)
    (hu : ((k : ℝ) + 4911 * U.length / (1000 * (k : ℝ))) * ((t : ℝ) - 1) < u) :
    ∃ M, Stable P U r t u M := by
  sorry

end Analysis
end Walras.Menus
