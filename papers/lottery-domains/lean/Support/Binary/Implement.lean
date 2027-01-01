module
public import Support.Binary.Statement
public import Support.Menu

/-!
# Menus attaining the binary payment bounds

Give one recommended outcome to each type in order L, I, J, E. We check
participation and all deviations, then sell the four outcomes with exit.
Resolving utility ties in the seller's favor can only increase each payment.
A repeated outcome simply duplicates a menu entry.
-/
@[expose] public section
namespace Support.Binary
open Lean Grind Std

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K]

private def recommends (v : Val K) (o : Offer K) (os : List (Offer K)) : Prop :=
  0 ≤ util v o ∧ ∀ b ∈ os, util v b ≤ util v o

private theorem implement {a c t : K} {w : Four K} (hw : valid a c t w)
    (pure : Bool) (l i j e : Offer K)
    (hf : ∀ o ∈ [l,i,j,e], feasible o)
    (hd : pure = true → ∀ o ∈ [l,i,j,e], pureOffer o)
    (hl : recommends (a,c) l [l,i,j,e])
    (hi : recommends (a+1,c) i [l,i,j,e])
    (hj : recommends (a,c+t) j [l,i,j,e])
    (he : recommends (a+1,c+t) e [l,i,j,e]) :
    ∃ m, Permitted pure (plane K) m ∧ SellerTies m ∧
      value w ⟨l.p,i.p,j.p,e.p⟩ ≤ revenue (μ a c t w) m := by
  let os := [l,i,j,e]
  refine ⟨sell os, ⟨sell_truth os hf, ?_⟩, sell_ties os, ?_⟩
  · intro hp v _
    rcases List.mem_cons.mp (sell_mem os v) with hv | hv
    · rw [hv]; simp [exitOption, pureOffer]
    exact hd hp _ hv
  · obtain ⟨_, _, _, _, wl, wi, wj, we⟩ := hw
    have bl := OrderedRing.mul_le_mul_of_nonneg_left
      (sell_bound os (a,c) l (by simp [os]) hl.1 hl.2) wl
    have bi := OrderedRing.mul_le_mul_of_nonneg_left
      (sell_bound os (a+1,c) i (by simp [os]) hi.1 hi.2) wi
    have bj := OrderedRing.mul_le_mul_of_nonneg_left
      (sell_bound os (a,c+t) j (by simp [os]) hj.1 hj.2) wj
    have be := OrderedRing.mul_le_mul_of_nonneg_left
      (sell_bound os (a+1,c+t) e (by simp [os]) he.1 he.2) we
    simp only [value, revenue, μ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    grind

/-- The six deterministic rows. Each result is a global truthful rule,
even for a law that gives zero weight to some or all reports. -/
theorem implement_det {a c t : K} {w : Four K} (hw : valid a c t w)
    (p : Four K) (hp : p ∈ det a c t) :
    ∃ m, Permitted true (plane K) m ∧ SellerTies m ∧
      value w p ≤ revenue (μ a c t w) m := by
  have ht := hw.2.2.1
  have ht' := hw.2.2.2.1
  simp only [det, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · -- X: separate sale at the two high prices.
    apply implement hw true ⟨0,0,0⟩ ⟨1,0,a+1⟩ ⟨0,1,c+t⟩ ⟨1,1,a+c+1+t⟩
    all_goals simp [feasible, pureOffer, recommends, util] <;> grind
  · -- S: sell the pair at the sum of the low prices.
    apply implement hw true ⟨1,1,a+c⟩ ⟨1,1,a+c⟩ ⟨1,1,a+c⟩ ⟨1,1,a+c⟩
    all_goals simp [feasible, pureOffer, recommends, util] <;> grind
  · -- P: good one at a or the pair at a+c+t.
    apply implement hw true ⟨1,0,a⟩ ⟨1,0,a⟩ ⟨1,1,a+c+t⟩ ⟨1,1,a+c+t⟩
    all_goals simp [feasible, pureOffer, recommends, util] <;> grind
  · -- Q: good two at c or the pair at a+c+1.
    apply implement hw true ⟨0,1,c⟩ ⟨1,1,a+c+1⟩ ⟨0,1,c⟩ ⟨1,1,a+c+1⟩
    all_goals simp [feasible, pureOffer, recommends, util] <;> grind
  · -- U: good two at c+t or the pair at a+c+1.
    apply implement hw true ⟨0,0,0⟩ ⟨1,1,a+c+1⟩ ⟨0,1,c+t⟩ ⟨1,1,a+c+1⟩
    all_goals simp [feasible, pureOffer, recommends, util] <;> grind
  · -- V: the pair at a+c+t.
    apply implement hw true ⟨0,0,0⟩ ⟨1,1,a+c+t⟩ ⟨1,1,a+c+t⟩ ⟨1,1,a+c+t⟩
    all_goals simp [feasible, pureOffer, recommends, util] <;> grind

/-- The two further rows need only one potentially fractional option each. -/
theorem implement_mix {a c t : K} {w : Four K} (hw : valid a c t w)
    (p : Four K) (hp : p ∈ mix a c t) :
    ∃ m, Permitted false (plane K) m ∧ SellerTies m ∧
      value w p ≤ revenue (μ a c t w) m := by
  have ht := hw.2.2.1
  have ht' := hw.2.2.2.1
  simp only [mix, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · -- F: add probability t of good one to the singleton in U.
    apply implement hw false ⟨0,0,0⟩ ⟨1,1,a+c+1⟩ ⟨t,1,c+t+a*t⟩ ⟨1,1,a+c+1⟩
    all_goals simp [feasible, recommends, util] <;> grind
  · -- G: add probability 1-t of good one as an alternative to V.
    apply implement hw false ⟨1-t,0,a*(1-t)⟩ ⟨1,1,a+c+t⟩ ⟨1,1,a+c+t⟩ ⟨1,1,a+c+t⟩
    all_goals simp [feasible, recommends, util] <;> grind

end Support.Binary
