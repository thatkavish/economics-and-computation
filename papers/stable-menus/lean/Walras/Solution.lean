module
public import Walras.Committee
public import Walras.Repair
public import Walras.Menus.Lower

@[expose] public section

namespace Walras.PublicGoods

/-- Unconditional stable-menu existence for all finite input lists. -/
theorem log_squared : MenuTarget 40 := by
  apply from_committee
  intro V G r gs vs k
  obtain ⟨M, hm, hs, hb⟩ := Walras.Committee.exists_committee_40 vs gs r k
  exact ⟨M, fun {j} hj => hm j hj, hs, hb⟩

/-- Conventional thresholds t and u. Here g is the length of the public
list gs. Awards are distinct, each has at least t users, and each absent
good would attract fewer than u users when added to the existing menu. -/
theorem stable_menus {V G : Type} [DecidableEq G] (vs : List V)
    (gs : List G) (r : V → G → Nat) (t u : Nat) (ht : 2 ≤ t)
    (hu : 40 * ((2 * gs.length).log2 + 1)^2 * (t-1) < u) :
    ∃ M : List G, M.Nodup ∧ M ⊆ gs ∧
        (∀ x ∈ M, t ≤ demand r vs (M.erase x) x) ∧
        ∀ j ∈ gs, j ∉ M → demand r vs M j < u := by
  obtain ⟨M,hn,hs,hv,hb⟩ := log_squared vs gs r (t-1)
  refine ⟨M,hn,hs,?_,?_⟩
  · intro x hx
    have := hv x hx
    omega
  · intro j hj _
    apply Nat.lt_of_le_of_lt (hb j hj)
    simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hu

theorem confirmation : PublishedClaim := @stable_menus

end Walras.PublicGoods
