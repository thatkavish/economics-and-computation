module
public import Std

/-!
# Stable menus of public goods

These are the finite statement of Theorem 1 and the rational implication
of Theorem 2. The electorate is a list of ballots. Enumerate the goods
once and give each ballot distinct positive ranks on its listed goods,
with larger numbers preferred and zero for unlisted goods. An offered
good is tested against the menu with that good erased. Each omitted good
is tested individually against the full menu. The empty menu is allowed.
The two proof holes are Comparator targets. The solution imports neither.
-/
@[expose] public section
namespace Walras.PublicGoods
variable {V G : Type}

/-- Whether voter v strictly prefers the good j to abstention and all members of M. -/
def wants (r : V → G → Nat) (M : List G) (j : G) (v : V) : Bool :=
  decide (0 < r v j) && M.all (fun x => decide (r v x < r v j))

/-- The number of occurrences in vs that would choose j if added to M.
If j is already in M, its demand against M is zero by strict comparison. -/
def demand (r : V → G → Nat) (vs : List V) (M : List G) (j : G) : Nat :=
  (vs.filter (wants r M j)).length

end Walras.PublicGoods

namespace Walras.Menus
open PublicGoods

/-- At every integer usage quota t at least two, a stable menu exists if the
entry threshold u exceeds 2.613 times (t minus one) times the squared bit
length of twice the goods-list length. Repeated goods increase that length.
The statement also allows tied scores under strict-winner counting. -/
theorem uniform_threshold {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (s : V → G → Nat) (t u : Nat) (ht : 2 ≤ t)
    (hu : 2613*((2*U.length).log2+1)^2*(t-1)/1000 < u) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
      (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
      ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  sorry

namespace Lower
variable {G V : Type}

/-- Each voter gives distinct scores to distinct positively ranked goods.
Zero may be assigned to several goods. -/
def strict (r : V → G → Nat) : Prop :=
  ∀ v x y, 0 < r v x → r v x = r v y → x = y

/-- For positive b, every complete strictly ranked profile has a stable menu
whenever the threshold ratio (u minus one) divided by (t minus one) is
at least a/b. The goods list contains every good exactly once. -/
def CompleteClaim (a b : Nat) : Prop :=
  ∀ {V G : Type} [DecidableEq G] (P : List V) (U : List G) (r : V → G → Nat),
  U.Nodup → (∀ y, y ∈ U) → strict r → (∀ x y, 0 < r x y) →
  ∀ t u : Nat, 2 ≤ t → 0 < u → a*(t-1) ≤ b*(u-1) →
    ∃ M : List G, M.Nodup ∧ M ⊆ U ∧
      (∀ x ∈ M, t ≤ demand r P (M.erase x) x) ∧
      ∀ j ∈ U, j ∉ M → demand r P M j < u

/-- Any universally sufficient rational ratio a/b exceeds
2.766696778137641396, even for complete rankings. -/
theorem numerical_barrier {a b : Nat} (hb : 0 < b) (claim : CompleteClaim a b) :
    2766696778137641396*b < 1000000000000000000*a := by
  sorry

end Lower
end Walras.Menus
