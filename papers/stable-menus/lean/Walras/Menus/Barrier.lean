module
public import Walras.Menus.Completion

@[expose] public section
/-! Exact constraints on any rational universal constant. Weights a/b use
only natural numbers. The denominator clears the last integer in u-1. -/

namespace Walras.Menus.Lower

open PublicGoods

theorem mass_pos (n : Nat) : 0 < mass n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.mul_pos (by decide) ih) ih

theorem cut_pos (n : Nat) : 0 < cut n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (mass_pos _) ih

theorem attack_pos (n : Nat) : 0 < attack n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- Universality on the restricted class of complete and strictly ranked
lists. Necessity here implies necessity for the unrestricted problem. -/
def CompleteClaim (a b : Nat) : Prop :=
  ∀ {V G : Type} [DecidableEq G] (P : List V) (U : List G) (r : V → G → Nat),
  U.Nodup → (∀ y, y ∈ U) → strict r → (∀ x y, 0 < r x y) →
  ∀ t u : Nat, 2 ≤ t → 0 < u → a*(t-1) ≤ b*(u-1) →
    ∃ M : List G, M.Nodup ∧ M ⊆ U ∧
      (∀ x ∈ M, t ≤ demand r P (M.erase x) x) ∧
      ∀ j ∈ U, j ∉ M → demand r P M j < u

/-- One replication per denominator unit suffices to remove rounding. -/
theorem necessary {a b : Nat} (hb : 0 < b) (claim : CompleteClaim a b) (n : Nat) :
    b * attack n ≤ a * cut n := by
  classical
  apply Nat.le_of_not_gt
  intro small
  let t := b*cut n+1
  let u := b*attack n
  have ht : 2 ≤ t := Nat.succ_le_succ (Nat.mul_pos hb (cut_pos n))
  have hu : 0 < u := Nat.mul_pos hb (attack_pos n)
  have e : a*(t-1) ≤ b*(u-1) := by
    rw [show t-1=b*cut n from rfl,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (show a*cut n ≤ b*attack n-1 by omega)
  obtain ⟨V,G,P,U,r,_,_,nd,full,hs,hr,bad⟩ :=
    complete_lower n b (3^n) t u (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.le_refl _)
  exact bad (claim P U r nd full hs hr t u ht hu e)

theorem strict_increase (n : Nat) :
    attack n * cut (n+1) < attack (n+1) * cut n := by
  rw [cut,attack]
  have h : 0 < attack n * cut n := Nat.mul_pos (attack_pos n) (cut_pos n)
  grind

private theorem surplus (n : Nat) (hn : 1 ≤ n) : mass n + 1 + (mass n + 1) ≤ mass (n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := mass_pos k
  have hp : 2 ≤ mass (k+1) := by
    rw [mass]
    have := Nat.le_mul_of_pos_right (3*mass k) h
    omega
  change mass (k+1)+1+(mass (k+1)+1) ≤ 3*mass (k+1)*mass (k+1)
  have := Nat.le_mul_of_pos_right (3*mass (k+1)) (by omega : 0 < mass (k+1))
  omega

/-- The upper envelope U_n/T_n times (1+2/m_n) is nonincreasing
for n≥1. Thus any proven rational ceiling on one such term works forever. -/
theorem envelope {a b n : Nat} (hn : 1 ≤ n)
    (h : b*attack n*(mass n+2) ≤ a*cut n*mass n) (k : Nat) :
    b*attack (n+k)*(mass (n+k)+2) ≤ a*cut (n+k)*mass (n+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    let i := n+k
    have hh : (mass i+1)*(mass (i+1)+2) ≤ (mass i+2)*mass (i+1) := by
      have := surplus i (by unfold i; omega)
      grind
    have h1 := Nat.mul_le_mul_left (b*attack i) hh
    have h2 := Nat.mul_le_mul_right (mass (i+1)) ih
    change b*attack (i+1)*(mass (i+1)+2) ≤ a*cut (i+1)*mass (i+1)
    rw [attack,cut]
    change b*attack i*(mass i+2)*mass (i+1) ≤ a*cut i*mass i*mass (i+1) at h2
    grind

def lo : Nat := 2766696778137641396
def den : Nat := 1000000000000000000

theorem enclosed (k : Nat) :
    lo * cut (6+k) < den * attack (6+k) ∧
    den * attack (6+k) < (lo+1)*cut (6+k) := by
  constructor
  · induction k with
    | zero => decide
    | succ k ih =>
      have f := Nat.mul_lt_mul_of_pos_left ih (mass_pos (6+k))
      have eq : 6+(k+1) = 6+k+1 := rfl
      rw [eq,attack,cut]
      grind
  · have e := envelope (a:=lo+1) (b:=den) (n:=6) (by decide) (by decide) k
    have p : 0 < den*attack (6+k) := Nat.mul_pos (by decide) (attack_pos _)
    apply Nat.lt_of_mul_lt_mul_right (a:=mass (6+k))
    rw [Nat.mul_add, Nat.mul_two] at e
    omega

/-- Strict numerical implication for any universal rational threshold. -/
theorem numerical_barrier {a b : Nat} (hb : 0 < b) (claim : CompleteClaim a b) :
    2766696778137641396*b < 1000000000000000000*a := by
  have h := necessary hb claim 6
  have c := Nat.mul_lt_mul_of_pos_left (enclosed 0).1 hb
  have d := Nat.mul_le_mul_left den h
  change lo*b < den*a
  apply Nat.lt_of_mul_lt_mul_right (a:=cut 6)
  -- Reassociate symbolically before transitivity. In particular avoid
  -- expanding the exponential recurrences in a ground arithmetic tactic.
  rw [Nat.add_zero, Nat.mul_left_comm b lo, Nat.mul_left_comm b den] at c
  rw [Nat.mul_assoc lo, Nat.mul_assoc den]
  exact Nat.lt_of_lt_of_le c d

end Walras.Menus.Lower
