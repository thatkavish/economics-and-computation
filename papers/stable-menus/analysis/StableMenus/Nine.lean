module
public import Walras.Menus.Completion

@[expose] public section

/-!
# The nine-good example from §6

Compute the ballots directly from the two applications of `liftRank` used
in the obstruction. Compare them as multisets, since their enumeration
order changes under the permutation. The reference pattern here is the
modulo-nine formula printed in §6.
-/

namespace Walras.Menus.Analysis.Nine
open Lower PublicGoods

abbrev Good := Color × Color × Unit
abbrev Voter := Color × (Color × Unit × Unit) × (Color × Unit × Unit)

def goods : List Good := copies (copies [()])
def voters : List Voter := pairs (pairs [()])
def rank : Voter → Good → Nat :=
  liftRank (liftRank (fun (_ _ : Unit) => 1) 1) 2

/-- The original numbering is copy-major. Exchange the two base-three digits. -/
def rename (x : Nat) : Nat := x / 3 + 3 * (x % 3)

/-- Extract the four listed goods, in descending order of their positive ranks. -/
def ballot (v : Voter) : List Nat :=
  [4, 3, 2, 1].flatMap fun k =>
    (goods.filter (fun x => rank v x == k)).map (fun x => goods.idxOf x)

/-- The list determines every original score. An unlisted good has index four. -/
theorem ballots_agree :
    ∀ v ∈ voters, (ballot v).length = 4 ∧
      ∀ x ∈ goods, rank v x = 4 - (ballot v).idxOf (goods.idxOf x) := by
  decide +kernel

/-- The cyclic four-entry prefixes, including multiplicities. -/
def prefixes : List (List Nat) :=
  (List.range 9).flatMap fun i =>
    [1, 4, 7].map fun d =>
      let j := (i+d) % 9
      [i, (i+3) % 9, j, (j+3) % 9]

theorem relabel :
    goods.length = 9 ∧ voters.length = 27 ∧
    ((List.range 9).map rename).Perm (List.range 9) ∧
    (voters.map (fun v => (ballot v).map rename)).Perm prefixes := by
  decide +kernel

private theorem bound : Dom (fun (_ _ : Unit) => 1) 1 := fun _ _ => Nat.le_refl _

theorem rank_bound : Dom rank 4 := lift_bound (lift_bound bound)

theorem rank_strict : strict rank := by
  apply lift_strict (lift_bound bound)
  apply lift_strict bound
  intro v x y _ _
  rfl

theorem obstruction : Obstruction rank voters goods 3 8 :=
  replicate_step _ (lift_bound bound) (replicate_step _ bound base_obstruction)

/-- Fill the remaining places in ascending order of the original good numbers.
The reverse list gives the smallest number the largest fallback score. -/
def completed := fillRanks goods.reverse rank

private theorem full (x : Good) : x ∈ goods.reverse := by
  obtain ⟨i, j, u⟩ := x
  exact List.mem_reverse.mpr (mem_copies.mpr (mem_copies.mpr (by simp)))

theorem complete_strict : strict completed ∧ ∀ v x, 0 < completed v x :=
  ⟨fill_strict full rank_strict, fill_pos⟩

def feasible (r : Voter → Good → Nat) (M : List Good) : Prop :=
  (∀ x ∈ M, 4 ≤ demand r voters (M.erase x) x) ∧
  (∀ j ∈ goods, j ∉ M → demand r voters M j < 8)

/-- The same universal proof rules out every menu for every completion. -/
theorem failure {r : Voter → Good → Nat} (ext : ExtendsRanks rank r)
    (M : List Good) (nd : M.Nodup) (sub : M ⊆ goods) : ¬feasible r M := by
  intro ok
  have h := no_solution_extended obstruction ext 1 (t' := 4) (u' := 8) (by decide) (by decide)
  rw [mulVoters, show (fun a : Voter => List.replicate 1 a) = (fun a => [a]) from
    funext (fun _ => List.replicate_one), List.flatMap_singleton'] at h
  exact h ⟨M, nd, sub, ok⟩

/-- All 512 bit masks fail on both profiles at t = 4 and u = 8. -/
theorem all_masks (mask : Fin 512) :
    let M := goods.filter (fun x => mask.val.testBit (goods.idxOf x))
    ¬feasible rank M ∧ ¬feasible completed M := by
  intro M
  have ss : M.Sublist goods := List.filter_sublist
  have nd : M.Nodup := List.Nodup.sublist ss (by decide)
  exact ⟨failure (fun _ _ hp => ⟨hp, fun _ => Iff.rfl⟩) M nd ss.subset,
    failure (fill_extends full) M nd ss.subset⟩

end Walras.Menus.Analysis.Nine
