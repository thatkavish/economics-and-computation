module
public import Support.Statement

/-!
# Finite menus and completion

Maximize utility and then payment, including the option to walk away.
A direct rule on positive atoms induces a global finite menu.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def exitOption : Offer K := ⟨0,0,0⟩

def Beats (v : Val K) (a b : Offer K) : Prop :=
  util v b ≤ util v a ∧ (util v b = util v a → b.p ≤ a.p)

private theorem beats_trans {v : Val K} {a b c : Offer K}
    (h : Beats v a b) (g : Beats v b c) : Beats v a c := by
  unfold Beats at *
  grind

theorem best (os : List (Offer K)) (v : Val K) :
    ∃ x, x ∈ exitOption :: os ∧ ∀ y ∈ exitOption :: os, Beats v x y := by
  induction os with
  | nil =>
    refine ⟨exitOption, by simp, ?_⟩
    simp [Beats]
  | cons a os ih =>
    obtain ⟨x, hx, hx'⟩ := ih
    by_cases h : Beats v a x
    · refine ⟨a, by simp, fun y hy => ?_⟩
      by_cases he : y = a
      · simp [he, Beats]
      exact beats_trans h (hx' y (by simp at *; grind))
    · have g : Beats v x a := by unfold Beats at *; grind
      refine ⟨x, by simp at *; grind, fun y hy => ?_⟩
      by_cases he : y = a
      · exact he.symm ▸ g
      exact hx' y (by simp at *; grind)

noncomputable def sell (os : List (Offer K)) (v : Val K) : Offer K :=
  Classical.choose (best os v)

theorem sell_mem (os : List (Offer K)) (v : Val K) :
    sell os v ∈ exitOption :: os :=
  (Classical.choose_spec (best os v)).1

private theorem sell_best (os : List (Offer K)) (v : Val K) :
    ∀ y ∈ exitOption :: os, Beats v (sell os v) y :=
  (Classical.choose_spec (best os v)).2

theorem sell_truth (os : List (Offer K)) (hf : ∀ o ∈ os, feasible o) :
    Truthful (plane K) (sell os) := by
  constructor
  · intro v _
    rcases List.mem_cons.mp (sell_mem os v) with h|h
    · rw [h]; unfold feasible exitOption; dsimp; grind
    exact hf _ h
  · intro v _
    have h := (sell_best os v exitOption (by simp)).1
    have he : util v exitOption = 0 := by simp [util, exitOption]; grind
    exact he ▸ h
  · exact fun v _ t _ => (sell_best os v _ (sell_mem os t)).1

theorem sell_ties (os : List (Offer K)) : SellerTies (sell os) := by
  intro v
  constructor
  · intro he
    apply (sell_best os v exitOption (by simp)).2
    rw [he]
    simp [util, exitOption]; grind
  · exact fun t => (sell_best os v _ (sell_mem os t)).2

theorem sell_bound (os : List (Offer K)) (v : Val K) (o : Offer K) (ho : o ∈ os)
    (hir : 0 ≤ util v o) (hub : ∀ t ∈ os, util v t ≤ util v o) :
    o.p ≤ (sell os v).p := by
  have h := sell_best os v o (by simp [ho])
  apply h.2
  apply Std.le_antisymm h.1
  rcases List.mem_cons.mp (sell_mem os v) with he|he
  · rw [he]
    have hex : util v exitOption = 0 := by simp [util, exitOption]; grind
    rw [hex]
    exact hir
  exact hub _ he

end Support
