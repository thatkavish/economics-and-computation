module
public import Mathlib.Basic.Real.Basic

/-!
# Common support classification and exact binary menus

An independent statement. One additive buyer, two goods, costless withholding,
truthfulness in expected utility and the free outside option. A law is a list
of atoms with nonnegative weights. Reports outside its positive atoms impose
no constraints on a competitor. The winner works even on the entire plane.
-/
@[expose] public section
namespace Support
open Lean Grind Std

abbrev Val (K : Type) := K × K

structure Offer (K : Type) where
  x : K
  y : K
  p : K

abbrev Rule (K : Type) := Val K → Offer K
abbrev Law (K : Type) := List (Val K × K)

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]

def util (v : Val K) (o : Offer K) : K := v.1 * o.x + v.2 * o.y - o.p

def feasible (o : Offer K) : Prop :=
  0 ≤ o.x ∧ o.x ≤ 1 ∧ 0 ≤ o.y ∧ o.y ≤ 1

def pureOffer (o : Offer K) : Prop :=
  (o.x = 0 ∨ o.x = 1) ∧ (o.y = 0 ∨ o.y = 1)

def active (μ : Law K) (v : Val K) : Prop := ∃ w, (v, w) ∈ μ ∧ 0 < w

structure Truthful (T : Val K → Prop) (m : Rule K) : Prop where
  box : ∀ v, T v → feasible (m v)
  ir : ∀ v, T v → 0 ≤ util v (m v)
  ic : ∀ v, T v → ∀ t, T t → util v (m t) ≤ util v (m v)

def Deterministic (T : Val K → Prop) (m : Rule K) : Prop :=
  ∀ v, T v → pureOffer (m v)

abbrev plane (K : Type) : Val K → Prop := fun _ => True

/-- If two direct reports maximize utility, the designated one pays at least
as much. The buyer can also decline the offer for free. -/
def SellerTies (m : Rule K) : Prop :=
  ∀ v, (util v (m v) = 0 → 0 ≤ (m v).p) ∧
    ∀ t, util v (m t) = util v (m v) → (m t).p ≤ (m v).p

def revenue (μ : Law K) (m : Rule K) : K :=
  (μ.map fun z => z.2 * (m z.1).p).sum

def OnSquare (S : K → Prop) (μ : Law K) : Prop :=
  ∀ z ∈ μ, 0 ≤ z.2 ∧ S z.1.1 ∧ S z.1.2

def Winner (μ : Law K) (d : Rule K) : Prop :=
  Truthful (plane K) d ∧ Deterministic (plane K) d ∧ SellerTies d ∧
    ∀ m : Rule K, Truthful (active μ) m → revenue μ m ≤ revenue μ d

def Universal (S : K → Prop) : Prop :=
  ∀ μ : Law K, OnSquare S μ → ∃ d, Winner μ d

/-- A strict failure even against deterministic competitors required to be
truthful only at the atoms. The improving rule has global IC, IR and tie choice. -/
def Gap (S : K → Prop) : Prop :=
  ∃ μ : Law K, OnSquare S μ ∧ μ.length ≤ 3 ∧
    ∃ m : Rule K, Truthful (plane K) m ∧ SellerTies m ∧
      ∀ d : Rule K, Truthful (active μ) d → Deterministic (active μ) d →
        revenue μ d < revenue μ m

def Good (S : K → Prop) : Prop :=
  (∃ l h, ∀ x, S x → x = l ∨ x = h) ∨
  (∃ a, 0 < a ∧ ∀ x, S x → x = 0 ∨ x = a ∨ x = 2 * a)

def Classification (K : Type) [Lean.Grind.Field K] [LE K] [LT K] : Prop :=
  ∀ S : K → Prop, (∀ x, S x → 0 ≤ x) →
    (Universal S ↔ Good S) ∧ (¬Good S → Gap S)

end Support

namespace Support
open Lean Grind Std
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-- Reference target only. The solution uses none of this module. -/
theorem classification : Classification K := by
  sorry

end Support

namespace Support.Binary
open Lean Grind Std

/-- Coordinates are in low-low, high-low, low-high, high-high order. -/
structure Four (K : Type) where
  l : K
  i : K
  j : K
  e : K

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]

def valid (a c t : K) (w : Four K) : Prop :=
  0 ≤ a ∧ 0 ≤ c ∧ 0 < t ∧ t ≤ 1 ∧ 0 ≤ w.l ∧ 0 ≤ w.i ∧ 0 ≤ w.j ∧ 0 ≤ w.e

def μ (a c t : K) (w : Four K) : Law K :=
  [((a,c),w.l), ((a+1,c),w.i), ((a,c+t),w.j), ((a+1,c+t),w.e)]

def value (w p : Four K) : K := w.l*p.l + w.i*p.i + w.j*p.j + w.e*p.e

def det (a c t : K) : List (Four K) :=
  [⟨0,a+1,c+t,a+c+1+t⟩, ⟨a+c,a+c,a+c,a+c⟩, ⟨a,a,a+c+t,a+c+t⟩,
   ⟨c,a+c+1,c,a+c+1⟩, ⟨0,a+c+1,c+t,a+c+1⟩, ⟨0,a+c+t,a+c+t,a+c+t⟩]

def mix (a c t : K) : List (Four K) :=
  [⟨0,a+c+1,c+t+a*t,a+c+1⟩, ⟨a*(1-t),a+c+t,a+c+t,a+c+t⟩]

def Permitted (pure : Bool) (T : Val K → Prop) (m : Rule K) : Prop :=
  Truthful T m ∧ (pure = true → Deterministic T m)

def Exact (pure : Bool) (ν : Law K) (w : Four K) (ps : List (Four K)) : Prop :=
  ∃ p ∈ ps, (∀ q ∈ ps, value w q ≤ value w p) ∧
    (∃ m, Permitted pure (plane K) m ∧ SellerTies m ∧ revenue ν m = value w p) ∧
    ∀ m, Permitted pure (active ν) m → revenue ν m ≤ value w p

def BinaryClaim (K : Type) [Lean.Grind.Field K] [LE K] [LT K] : Prop :=
  ∀ (a c t : K) (w : Four K), valid a c t w →
    Exact true (μ a c t w) w (det a c t) ∧
    Exact false (μ a c t w) w (mix a c t ++ det a c t)

variable [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-- Optimal deterministic and unrestricted expected revenues for every
binary prior, allowing unequal gaps and arbitrary correlation. -/
theorem exact_binary : BinaryClaim K := by
  sorry
end Support.Binary

namespace Support.Binary
open Lean Grind Std
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-- A deterministic optimum for every joint law on the rectangle,
including all laws with missing types, iff the longer interval
starts at zero or the two gaps agree. -/
theorem universal_binary (a c t : K) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (∀ w, valid a c t w → ∃ d, Winner (μ a c t w) d) ↔ (a = 0 ∨ t = 1) := by
  sorry

/-- For independent binary values, each law admits some globally truthful
deterministic optimum exactly in the three cases below. The cross product
identity is equivalent to independence when total mass is positive. -/
theorem universal_product (a c t : K) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (∀ w, valid a c t w → w.l * w.e = w.i * w.j → ∃ d, Winner (μ a c t w) d) ↔
      (a = 0 ∨ c = 0 ∨ t = 1) := by
  sorry

end Support.Binary

namespace Support.Binary
open Lean Grind Std
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

def Optimum (pure : Bool) (ν : Law K) (r : K) : Prop :=
  (∃ m, Permitted pure (plane K) m ∧ SellerTies m ∧ revenue ν m = r) ∧
  ∀ d, Permitted pure (active ν) d → revenue ν d ≤ r
end Support.Binary

namespace Support.FourTypes
open Lean Grind Std
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-- Every finite law on the designated triple admits a deterministic winner. -/
def Safe3 (x y z : Val K) : Prop :=
  ∀ μ : Law K, (∀ r ∈ μ, 0 ≤ r.2 ∧ (r.1 = x ∨ r.1 = y ∨ r.1 = z)) →
    ∃ d, Winner μ d

abbrev A (K : Type) [Lean.Grind.Field K] : Val K := (1,0)
abbrev B (K : Type) [Lean.Grind.Field K] : Val K := (0,1)
abbrev H (K : Type) [Lean.Grind.Field K] : Val K := (2,2)
abbrev L (K : Type) [Lean.Grind.Field K] : Val K := (1,3)

def exampleLaw (K : Type) [Lean.Grind.Field K] : Law K :=
  [(A K,2),(B K,2),(H K,1),(L K,1)]

/-- Four points about which every three-point restriction is misleading. -/
theorem four_are_necessary :
    Safe3 (A K) (B K) (H K) ∧ Safe3 (A K) (B K) (L K) ∧
    Safe3 (A K) (H K) (L K) ∧ Safe3 (B K) (H K) (L K) ∧
    Binary.Optimum true (exampleLaw K) 8 ∧ Binary.Optimum false (exampleLaw K) 9 ∧
    (8 : K) < 9 := by
  sorry

end Support.FourTypes

noncomputable section
namespace Sharp
open Support Support.Binary

/-- Independence restricts weights only when requested. No positive-mass
assumption is needed for the universal statement. -/
def Fits (indep : Bool) (a c t : ℝ) (w : Four ℝ) : Prop :=
  valid a c t w ∧ (indep = true → w.l * w.e = w.i * w.j)

/-- The inequality concerns the two optimal revenues. The witness has
total probability one and strictly positive deterministic revenue. -/
def Tight (indep : Bool) (k : ℝ) : Prop :=
  (∀ a c t w, Fits indep a c t w →
    ∃ D R : ℝ, Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) R ∧ R ≤ k * D) ∧
  (∃ a c t w, Fits indep a c t w ∧ w.l + w.i + w.j + w.e = 1 ∧
    ∃ D : ℝ, 0 < D ∧ Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) (k * D))

theorem sharp_correlated :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ ρ^3-3*ρ+1 = 0 ∧
      1.150644251426 < 1+ρ/(3-2*ρ) ∧ 1+ρ/(3-2*ρ) < 1.150644251427 ∧
      Tight false (1+ρ/(3-2*ρ)) := by
  sorry

theorem sharp_independent :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q^2+q = 1 ∧
      1.090169943749 < 1+q^5 ∧ 1+q^5 < 1.090169943750 ∧
      Tight true (1+q^5) := by
  sorry

def SimpleRev (a c t : ℝ) (w : Four ℝ) : ℝ :=
  let m := w.l+w.i+w.j+w.e
  max (max (m*a) ((w.i+w.e)*(a+1)) + max (m*c) ((w.j+w.e)*(c+t))) ((w.i+w.j+w.e)*(a+c+t))

def SimpleTight (k : ℝ) : Prop :=
  (∀ a c t w, Fits true a c t w →
    ∃ R : ℝ, Optimum false (μ a c t w) R ∧ R ≤ k * SimpleRev a c t w) ∧
  (∃ a c t w, Fits true a c t w ∧ w.l + w.i + w.j + w.e = 1 ∧
    0 < SimpleRev a c t w ∧ Optimum false (μ a c t w) (k * SimpleRev a c t w))

theorem simple_sharp (q : ℝ) (hq : 0 < q) (hqe : q^2+q = 1) : SimpleTight (1+q^5) := by
  sorry

def Receipt (m v p : ℝ) : ℝ := if p ≤ v then m*p else 0

def SeparateSale (a c t : ℝ) (w : Four ℝ) (p r : ℝ) : ℝ :=
  Receipt (w.l+w.j) a p + Receipt (w.i+w.e) (a+1) p +
  (Receipt (w.l+w.i) c r + Receipt (w.j+w.e) (c+t) r)

def BundleSale (a c t : ℝ) (w : Four ℝ) (p : ℝ) : ℝ :=
  Receipt w.l (a+c) p + Receipt w.i (a+c+1) p +
  Receipt w.j (a+c+t) p + Receipt w.e (a+c+1+t) p

theorem simple_optimal (a c t : ℝ) (w : Four ℝ) (hv : valid a c t w) :
    IsGreatest {r | (∃ p z, r = SeparateSale a c t w p z) ∨
      (∃ p, r = BundleSale a c t w p)} (SimpleRev a c t w) := by
  sorry

end Sharp
