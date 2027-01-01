module
public import Support.Binary

/-!
# A fifteen percent revenue gain

The low-low, high-low and low-high types each occur with probability 1/3.
The high-high type has no mass. As in the main theorem, competitors can
choose any feasible allocations and payments in the ordered field.
-/
@[expose] public section
namespace Support.Binary
open Lean Grind Std OrderedRing
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- The revenue bound applies on the support. A global rule attains it. -/
def Optimum (pure : Bool) (ν : Law K) (r : K) : Prop :=
  (∃ m, Permitted pure (plane K) m ∧ SellerTies m ∧ revenue ν m = r) ∧
  ∀ d, Permitted pure (active ν) d → revenue ν d ≤ r

omit [LawfulOrderLT K] [OrderedRing K] in
private theorem of_rows {pure : Bool} {ν : Law K} {w : Four K}
    {ps : List (Four K)} {r : K} (exactRows : Exact pure ν w ps)
    (upper : ∀ p ∈ ps, value w p ≤ r) (lower : ∃ p ∈ ps, r = value w p) :
    Optimum pure ν r := by
  obtain ⟨p,hp,best,attained,bound⟩ := exactRows
  obtain ⟨q,hq,rfl⟩ := lower
  have h := Std.le_antisymm (upper p hp) (best q hq)
  rw [← h]
  exact ⟨attained,bound⟩

/-- With positive mass on just three of the four corners, the optimal
lottery raises revenue from 4/5 to 23/25, a relative gain of 15%. -/
theorem fifteen_percent :
    let ν := μ (3/5 : K) (1/5) (2/5) ⟨1/3,1/3,1/3,0⟩
    Optimum true ν (4/5) ∧ Optimum false ν (23/25) ∧
      (23/25 : K) = (1 + 15/100) * (4/5) := by
  let w : Four K := ⟨1/3,1/3,1/3,0⟩
  have ok : valid (3/5) (1/5) (2/5) w := by
    unfold w valid
    dsimp
    grind
  obtain ⟨detRows,allRows⟩ := exact_binary _ _ _ _ ok
  refine ⟨of_rows detRows ?_ ?_, of_rows allRows ?_ ?_, by grind⟩
  · simp [det, value, w]
    grind
  · -- The second deterministic row offers the pair alone.
    simp [det, value, w]
    exact Or.inr (Or.inl (by grind))
  · simp [mix, det, value, w]
    grind
  · -- The second lottery row offers the pair or a chance at the first good.
    simp [mix, det, value, w]
    exact Or.inr (Or.inl (by grind))

end Support.Binary
