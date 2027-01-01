module
public import Walras.Menus.Harmonic
public import Walras.Committee

@[expose] public section

/-!
An unconditional stable-menu theorem with an unequal budget schedule.
For n with g < 2^n−1, B = floor(C T 2^n n (n+H_n)/(4*(2^n−1−g))).
Here H_n is the harmonic number and T is one less than the minimum support.
-/
namespace Walras.Menus

open Plan
variable {G V : Type} [DecidableEq G] {s : V → G → Nat} {P : List V} {U : List G}

def numerator (A n : Nat) : Nat :=
  (A*2^n)*n*(n*fac n+harmonic n)

def denominator (g n : Nat) : Nat :=
  4 * fac n * (slots n - g)

def optimizedFee (g A n : Nat) : Nat :=
  numerator A n / denominator g n

theorem den_pos {g n : Nat} (hg : g < slots n) : 1 < denominator g n := by
  have h1 := fac_pos n
  have h2 := Nat.le_mul_of_pos_right (4*fac n) (show 0 < slots n - g by omega)
  unfold denominator
  omega

private theorem max_one_div (p q : Nat) (hq : 1 < q) : max 1 p / q = p / q := by
  by_cases hp : 0 < p
  · rw [Nat.max_eq_right hp]
  · rw [show p=0 by omega, Nat.max_eq_left (by decide), Nat.div_eq_of_lt hq, Nat.zero_div]

/-- This transfer depends on the committee theorem through its coefficient C.
It places no restriction on the distribution of ballots in a deletion batch. -/
theorem optimized_from_committee {C : Nat} (T : Nat)
    (comm : PublicGoods.CommitteeBound s U C) {n : Nat} (hg : U.length < slots n) :
    ∃ N, PublicGoods.stable s P U N T (optimizedFee U.length (C*T) n) := by
  let z := numerator (C*T) n
  let q := denominator U.length n
  have hq : 1 < q := den_pos hg
  have hn : 0 < max 1 z := by omega
  obtain ⟨p, valid, cost⟩ := harmonic_plan (C*T) n (max 1 z) q (.inr hn) (by omega)
  have rhs : q*(C*T*2^n)*n*(n*fac n + harmonic n) ≤
      4 * (max 1 z) * fac n * (slots n - U.length) := by
    have h1 := Nat.mul_le_mul_left q (Nat.le_max_right 1 z)
    have h2 : q*(C*T*2^n)*n*(n*fac n + harmonic n) = q*z := by
      simp only [z, numerator, Nat.mul_assoc]
    rw [h2]
    apply Nat.le_trans h1
    simp only [q, denominator, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.le_refl]
  have h3 := Nat.le_of_mul_le_mul_left (Nat.le_trans cost rhs)
    (Nat.mul_pos (Nat.mul_pos (by decide) hn) (fac_pos n))
  have horizon : U.length + p.spend (slots n) ≤ slots n := by omega
  have cover := valid.cover
  rw [max_one_div z q hq] at cover
  exact transfer comm valid.online valid.book horizon cover

omit [DecidableEq G] in
theorem verified_committee (s : V → G → Nat) (U : List G) :
    PublicGoods.CommitteeBound s U 40 := by
  intro W k
  obtain ⟨R, sub, card, bound⟩ := Walras.Committee.exists_committee_40 W U s k
  exact ⟨R, fun {j} hj => sub j hj, card, bound⟩

theorem optimized_40 (P : List V) (U : List G) (s : V → G → Nat) (T n : Nat)
    (hg : U.length < slots n) :
    ∃ N, PublicGoods.stable s P U N T (optimizedFee U.length (40*T) n) :=
  optimized_from_committee T (verified_committee s U) hg

/-- Both conventional integer thresholds, for every choice of the height n.
For a fixed g and t one may take the most favorable height. -/
theorem optimized_threshold (P : List V) (U : List G) (s : V → G → Nat)
    (t u n : Nat) (ht : 2 ≤ t) (hg : U.length < 2^n - 1)
    (hu : optimizedFee U.length (40*(t-1)) n < u) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
      (∀ x ∈ N, t ≤ PublicGoods.demand s P (N.erase x) x) ∧
      ∀ j ∈ U, j ∉ N → PublicGoods.demand s P N j < u := by
  obtain ⟨N, hn, sub, viable, bound⟩ := optimized_40 P U s (t-1) n hg
  refine ⟨N, hn, sub, ?_, ?_⟩
  · intro x hx
    have := viable x hx
    omega
  · exact fun j hj _ => Nat.lt_of_le_of_lt (bound j hj) hu

end Walras.Menus
