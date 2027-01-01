module
public import Std

@[expose] public section

/-!
The target for the stable-menu proof. Zero is the outside option, positive
numbers are acceptable, and a higher number is preferred. A strict list can
be represented by giving its entries decreasing positive ranks and all
unlisted goods rank zero. Equal positive ranks are allowed here too. In that
case the feasibility test conservatively counts only unique first choices.
Voter records are counted with multiplicity.
-/
namespace Walras.PublicGoods
variable {V G : Type}

def wants (r : V → G → Nat) (M : List G) (j : G) (v : V) : Bool :=
  decide (0 < r v j) && M.all (fun x => decide (r v x < r v j))

def demand (r : V → G → Nat) (vs : List V) (M : List G) (j : G) : Nat :=
  (vs.filter (wants r M j)).length

/-- For each offered good, count residents who strictly prefer it to
abstention and all the other offers. The minimum required count is T+1. -/
def viable [DecidableEq G] (r : V → G → Nat) (vs : List V) (M : List G) (T : Nat) : Prop :=
  ∀ x ∈ M, T < demand r vs (M.erase x) x

def stable [DecidableEq G] (r : V → G → Nat) (vs : List V) (gs M : List G)
    (T B : Nat) : Prop :=
  M.Nodup ∧ M ⊆ gs ∧ viable r vs M T ∧
  ∀ j ∈ gs, demand r vs M j ≤ B

/-- Independently readable goal. The coefficient C is visible in the statement. -/
def MenuTarget (C : Nat) : Prop :=
  ∀ {V G : Type} [DecidableEq G] (vs : List V) (gs : List G) (r : V → G → Nat) (T : Nat),
    let L := (2 * gs.length).log2 + 1
    ∃ M, stable r vs gs M T (L * (C * L * T))

/-- The statement for the 31 December note. Compare it directly with Theorem 1.
This file imports only Std and is independent of the proof. -/
def PublishedClaim : Prop :=
  ∀ {V G : Type} [DecidableEq G] (vs : List V) (gs : List G)
    (r : V → G → Nat) (t u : Nat), 2 ≤ t →
    40 * ((2 * gs.length).log2 + 1)^2 * (t-1) < u →
    ∃ M : List G, M.Nodup ∧ M ⊆ gs ∧
      (∀ x ∈ M, t ≤ demand r vs (M.erase x) x) ∧
      ∀ j ∈ gs, j ∉ M → demand r vs M j < u

end Walras.PublicGoods
