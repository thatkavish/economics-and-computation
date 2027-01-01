module
import Support

/-! Independent specialization and audit of dependencies. -/
open Lean Grind Std Support

#check @Support.classification
#print Support.Classification
#print Support.Good
#print Support.Universal
#print Support.Gap
#print Support.Winner
#print Support.Truthful
#print Support.SellerTies
#print Support.revenue
#print Support.active
#print Support.OnSquare
#print Support.feasible
#print Support.pureOffer
#print Support.util
#check @Support.Binary.exact_binary
#print Support.Binary.BinaryClaim
#print Support.Binary.Exact
#print Support.Binary.Permitted
#print Support.Binary.det
#print Support.Binary.mix
#print axioms Support.equal_spacing
#print axioms Support.dominate
#print axioms Support.negative
#print axioms Support.classification
#print axioms Support.Binary.exact_binary

example : Support.Binary.BinaryClaim Rat := Support.Binary.exact_binary
example : Classification Rat := Support.classification
example {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (a : K) (ha : 0 < a) (μ : Law K)
    (hμ : ∀ z ∈ μ, 0 ≤ z.2 ∧ (z.1.1=0 ∨ z.1.1=a ∨ z.1.1=2*a) ∧
      (z.1.2=0 ∨ z.1.2=a ∨ z.1.2=2*a)) :
    ∃ d : Rule K, Truthful (plane K) d ∧ Deterministic (plane K) d ∧ SellerTies d ∧
      ∀ m : Rule K, Truthful (active μ) m → revenue μ m ≤ revenue μ d := by
  obtain ⟨i,hi⟩ := Support.equal_spacing ha μ hμ
  exact ⟨_,hi⟩

#check @Support.Binary.universal_binary
#print axioms Support.Binary.universal_binary

example (a c t : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (h : t ≤ 1) :
    (∀ w, Binary.valid a c t w → ∃ d, Winner (Binary.μ a c t w) d) ↔
      (a = 0 ∨ t = 1) :=
  Binary.universal_binary a c t ha hc ht h

-- Non-vacuity. These two assertions exhibit both answers at the same low levels.
example : ∀ w, Binary.valid (1:Rat) 2 1 w → ∃ d, Winner (Binary.μ 1 2 1 w) d :=
  (Binary.universal_binary 1 2 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).mpr (.inr rfl)

example : ¬(∀ w, Binary.valid (1:Rat) 2 (1/2) w →
    ∃ d, Winner (Binary.μ 1 2 (1/2) w) d) := by
  intro all
  have k := (Binary.universal_binary 1 2 (1/2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).mp all
  exact (by decide +kernel : ¬ ((1:Rat) = 0 ∨ (1:Rat)/2 = 1)) k

-- This economic example is an extra consequence of the catalogue.
#check @Support.Binary.fifteen_percent
#print axioms Support.Binary.fifteen_percent

example :
    let ν := Binary.μ (3/5 : Rat) (1/5) (2/5) ⟨1/3,1/3,1/3,0⟩
    Binary.Optimum true ν (4/5) ∧ Binary.Optimum false ν (23/25) ∧
      (23/25 : Rat) = (1 + 15/100) * (4/5) :=
  Binary.fifteen_percent

#check @Support.Binary.product_marginals_iff
#print axioms Support.Binary.product_marginals_iff
#check @Support.Binary.universal_product
#print axioms Support.Binary.universal_product

example (a c t : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (hu : t ≤ 1) :
    (∀ w, Binary.valid a c t w → w.l * w.e = w.i * w.j →
      ∃ d, Winner (Binary.μ a c t w) d) ↔
        (a = 0 ∨ c = 0 ∨ t = 1) :=
  Binary.universal_product a c t ha hc ht hu

-- A zero low value on the shorter interval suffices under independence.
-- On precisely this rectangle, allowing correlation reverses the conclusion.
example :
    (∀ w, Binary.valid (1:Rat) 0 (1/2) w → w.l * w.e = w.i * w.j →
      ∃ d, Winner (Binary.μ 1 0 (1/2) w) d) ∧
    ¬ (∀ w, Binary.valid (1:Rat) 0 (1/2) w →
      ∃ d, Winner (Binary.μ 1 0 (1/2) w) d) := by
  constructor
  · exact (Binary.universal_product 1 0 (1/2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).mpr (.inr (.inl rfl))
  · intro all
    have k := (Binary.universal_binary 1 0 (1/2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).mp all
    exact (by decide +kernel : ¬ ((1:Rat) = 0 ∨ (1:Rat)/2 = 1)) k

-- The determinant criterion includes the all-zero table. This is a
-- statement about weights only, since such a table cannot be normalized.
example : ∃ d, Winner (Binary.μ (1:Rat) 0 (1/2) ⟨0,0,0,0⟩) d := by
  apply (Binary.universal_product 1 0 (1/2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).mpr (.inr (.inl rfl))
  · unfold Binary.valid; decide +kernel
  · decide +kernel

#check @Support.FourTypes.four_are_necessary
#print axioms Support.FourTypes.four_are_necessary
