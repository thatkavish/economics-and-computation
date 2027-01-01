module
public import Support.Statement

/-!
# Exact revenues for arbitrary binary rectangles

Normalize the larger gap to one. The smaller gap is t. The row order
is low-low, high-low, low-high, high-high. A zero weight removes a
report from the competitor's constraints.
-/
@[expose] public section
namespace Support.Binary
open Lean Grind Std

structure Four (K : Type) where
  l : K
  i : K
  j : K
  e : K

variable {K : Type} [Field K] [LE K] [LT K]

def valid (a c t : K) (w : Four K) : Prop :=
  0 ≤ a ∧ 0 ≤ c ∧ 0 < t ∧ t ≤ 1 ∧ 0 ≤ w.l ∧ 0 ≤ w.i ∧ 0 ≤ w.j ∧ 0 ≤ w.e

def μ (a c t : K) (w : Four K) : Law K :=
  [((a,c),w.l), ((a+1,c),w.i), ((a,c+t),w.j), ((a+1,c+t),w.e)]

def value (w p : Four K) : K := w.l*p.l + w.i*p.i + w.j*p.j + w.e*p.e

/-- Four separate sales and two bundled options with deterministic allocations. -/
def det (a c t : K) : List (Four K) :=
  [⟨0,a+1,c+t,a+c+1+t⟩, ⟨a+c,a+c,a+c,a+c⟩, ⟨a,a,a+c+t,a+c+t⟩,
   ⟨c,a+c+1,c,a+c+1⟩, ⟨0,a+c+1,c+t,a+c+1⟩, ⟨0,a+c+t,a+c+t,a+c+t⟩]

/-- At most two additional payment vectors. -/
def mix (a c t : K) : List (Four K) :=
  [⟨0,a+c+1,c+t+a*t,a+c+1⟩, ⟨a*(1-t),a+c+t,a+c+t,a+c+t⟩]

def Permitted (pure : Bool) (T : Val K → Prop) (m : Rule K) : Prop :=
  Truthful T m ∧ (pure = true → Deterministic T m)

def Exact (pure : Bool) (ν : Law K) (w : Four K) (ps : List (Four K)) : Prop :=
  ∃ p ∈ ps, (∀ q ∈ ps, value w q ≤ value w p) ∧
    (∃ m, Permitted pure (plane K) m ∧ SellerTies m ∧ revenue ν m = value w p) ∧
    ∀ m, Permitted pure (active ν) m → revenue ν m ≤ value w p

def BinaryClaim (K : Type) [Field K] [LE K] [LT K] : Prop :=
  ∀ (a c t : K) (w : Four K), valid a c t w →
    Exact true (μ a c t w) w (det a c t) ∧
    Exact false (μ a c t w) w (mix a c t ++ det a c t)

end Support.Binary
