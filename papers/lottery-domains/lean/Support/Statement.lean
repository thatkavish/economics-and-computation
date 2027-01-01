module
public import Std

/-!
# Which common supports always admit deterministic optimal auctions?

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

variable {K : Type} [Field K] [LE K] [LT K]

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

def Classification (K : Type) [Field K] [LE K] [LT K] : Prop :=
  ∀ S : K → Prop, (∀ x, S x → 0 ≤ x) →
    (Universal S ↔ Good S) ∧ (¬Good S → Gap S)

end Support
