module
public import Support.Average

/-!
# Nine deterministic menus

Post both singleton prices and the pair price. All lower bounds come from
utility comparisons with free exit and these three offers, including ties.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

namespace Tag

noncomputable def posted (p q r : K) : Rule K :=
  sell [⟨1,0,p⟩, ⟨0,1,q⟩, ⟨1,1,r⟩]

private theorem posted_ok (p q r : K) :
    Truthful (plane K) (posted p q r) ∧ Deterministic (plane K) (posted p q r) ∧
    SellerTies (posted p q r) := by
  refine ⟨sell_truth _ ?_, ?_, sell_ties _⟩
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl|rfl|rfl <;> simp [feasible] <;> grind
  · intro v _
    have h := sell_mem [⟨1,0,p⟩, ⟨0,1,q⟩, ⟨1,1,r⟩] v
    change posted p q r v ∈ _ at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> simp [pureOffer, exitOption]

private theorem lower (p q r x y z : K) (hn : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r)
    (h : z ≤ 0 ∨
      (z ≤ p ∧ 0 ≤ x-p ∧ y-q ≤ x-p ∧ x+y-r ≤ x-p) ∨
      (z ≤ q ∧ 0 ≤ y-q ∧ x-p ≤ y-q ∧ x+y-r ≤ y-q) ∨
      (z ≤ r ∧ 0 ≤ x+y-r ∧ x-p ≤ x+y-r ∧ y-q ≤ x+y-r)) :
    z ≤ (posted p q r (x,y)).p := by
  let os : List (Offer K) := [⟨1,0,p⟩,⟨0,1,q⟩,⟨1,1,r⟩]
  rcases h with h|h|h|h
  · have hm := sell_mem os (x,y)
    change posted p q r (x,y) ∈ _ at hm
    simp only [os, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he|he|he|he <;> rw [he] <;> dsimp [exitOption] <;> grind
  · apply Std.le_trans h.1
    apply sell_bound os (x,y) ⟨1,0,p⟩ (by simp [os])
    · simp [util]; grind
    intro t ht
    simp only [os,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> simp [util] <;> grind
  · apply Std.le_trans h.1
    apply sell_bound os (x,y) ⟨0,1,q⟩ (by simp [os])
    · simp [util]; grind
    intro t ht
    simp only [os,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> simp [util] <;> grind
  · apply Std.le_trans h.1
    apply sell_bound os (x,y) ⟨1,1,r⟩ (by simp [os])
    · simp [util]; grind
    intro t ht
    simp only [os,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> simp [util] <;> grind

noncomputable def menu (a h : K) (i : Tag) : Rule K :=
  posted (row h h a h a h a h a i) (row h h h a a h h a a i)
    (row (2*h) (h+a) (h+a) (h+a) (h+a) (2*a) (2*a) (2*a) (2*a) i)

theorem menu_ok (a h : K) (i : Tag) :
    Truthful (plane K) (menu a h i) ∧ Deterministic (plane K) (menu a h i) ∧
    SellerTies (menu a h i) := posted_ok _ _ _

/- `a` is the low value and `h` the high one on the binary square.
We also certify axis types on the ternary square when h = 2a. -/
section
variable {a h : K}
theorem priceC (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row 0 0 a a a (2*a) (2*a) (2*a) (2*a) i ≤ (menu a h i (a,a)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceD₁ (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row h (h+a) a (h+a) a (2*a) (2*a) (2*a) (2*a) i ≤ (menu a h i (h,a)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceD₂ (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row h (h+a) (h+a) a a (2*a) (2*a) (2*a) (2*a) i ≤ (menu a h i (a,h)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceE (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row (2*h) (h+a) (h+a) (h+a) (h+a) (2*a) (2*a) (2*a) (2*a) i ≤ (menu a h i (h,h)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceO (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row 0 0 0 0 0 0 0 0 0 i ≤ (menu a h i (0,0)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceA₁ (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row 0 0 a 0 a 0 a 0 a i ≤ (menu a h i (a,0)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceA₂ (ha : 0 ≤ a) (hh : a < h) (i : Tag) :
    row 0 0 0 a a 0 0 a a i ≤ (menu a h i (0,a)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceB₁ (ha : 0 ≤ a) (hh : h = 2*a) (i : Tag) :
    row h h a h a h a h a i ≤ (menu a h i (h,0)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

theorem priceB₂ (ha : 0 ≤ a) (hh : h = 2*a) (i : Tag) :
    row h h h a a h h a a i ≤ (menu a h i (0,h)).p := by
  cases i <;> simp only [menu, row] <;> apply lower <;> grind

end
end Tag
end Support
