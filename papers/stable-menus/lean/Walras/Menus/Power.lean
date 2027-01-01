module
public import Std

@[expose] public section

/-!
Rational certificate for the uncovered fraction of a greedy committee.
Only integer algebra and a comparison of fixed powers of integers are used.
-/

namespace Walras.Menus.Tail

/-- The second-order truncation of the binomial expansion. Adding a term
on the right avoids using subtraction for n(n−1). -/
private theorem binomial (z n : Nat) :
    (z*z + 10*n*z + 50*n*n) * z^n ≤
      z*z*(z+10)^n + 50*n*z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (z+10) ih
    have hsq : n ≤ n*n := by
      by_cases n0 : n = 0
      · simp [n0]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero n0)
    have rem := Nat.mul_le_mul_right (z^n) hsq
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

/-- At the much finer spacing Q=256 both leading correction terms can
be made independent of n. -/
private theorem fine_step (z n : Nat) (hz : z + 5 = 1024*n) (hn : 0 < n) :
    1058866*z^n ≤ 1048576*(z+10)^n := by
  have h := binomial z n
  have pos : 0 < z := by omega
  have lower : 1058866*(z*z) + 1048576*(50*n) ≤
      1048576*(z*z+10*n*z+50*n*n) := by
    have h1 : z+5 ≤ n*(2*z+5) :=
      Nat.le_trans (by omega : z+5 ≤ 2*z+5) (Nat.le_mul_of_pos_left _ hn)
    have hz1 := congrArg (fun k => k*k) hz
    have hz2 := congrArg (fun k => n*k) hz
    have hz3 := congrArg (fun k => z*k) hz
    grind
  have h1 := Nat.mul_le_mul_right (z^n) lower
  have h2 := Nat.mul_le_mul_left 1048576 h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
  grind

private theorem ratio_pow {a b c d : Nat} (n : Nat) (h : a*b ≤ c*d) :
    a^n*b^n ≤ c^n*d^n := by
  simpa only [Nat.mul_pow] using Nat.pow_le_pow_left h n

private theorem refine_once (n : Nat) (hn : 2 ≤ n) :
    (4*n-5)^n * (4*(2*n)+5)^(2*n) ≤ (4*n+5)^n * (4*(2*n)-5)^(2*n) := by
  have h : (4*n-5)*((4*(2*n)+5)^2) ≤ (4*n+5)*((4*(2*n)-5)^2) := by
    have ident (y : Nat) : y*((2*y+15)^2) + 250 = (y+10)*((2*y+5)^2) := by
      simp only [Nat.pow_two]
      grind
    rw [show 4*n+5 = (4*n-5)+10 by omega,
        show 4*(2*n)+5 = 2*(4*n-5)+15 by omega,
        show 4*(2*n)-5 = 2*(4*n-5)+5 by omega, ← ident]
    omega
  have t := ratio_pow n h
  simpa only [← Nat.pow_mul] using t

private theorem refine_many (n d : Nat) (hn : 2 ≤ n) :
    (4*n-5)^n * (4*(2^d*n)+5)^(2^d*n) ≤
    (4*n+5)^n * (4*(2^d*n)-5)^(2^d*n) := by
  induction d with
  | zero => simp [Nat.mul_comm]
  | succ d ih =>
    let m := 2^d*n
    have hp : 2 ≤ m := Nat.le_trans hn (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    have h := refine_once m hp
    have h1 := Nat.mul_le_mul_right ((4*(2*m)+5)^(2*m)) ih
    have h2 := Nat.mul_le_mul_left ((4*n+5)^n) h
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=m) (by omega : 0 < 4*m+5))
    unfold m at *
    grind

private theorem chain {a b c d e f : Nat}
    (h : a*d ≤ b*c) (k : c*f ≤ d*e) (hd : 0 < d) : a*f ≤ b*e := by
  have l := Nat.mul_le_mul_right f h
  have r := Nat.mul_le_mul_left b k
  apply Nat.le_of_mul_le_mul_right _ hd
  grind

private theorem rational (n : Nat) (hn : 2 ≤ n) :
    (4*(256*n)-5)^(256*n)*1000000 ≤ (4*(256*n)+5)^(256*n)*82089 := by
  let z := 4*(256*n)-5
  have hz : z+5 = 1024*n := by unfold z; omega
  have fine := fine_step z n hz (by omega)
  have f := ratio_pow 256 fine
  have fixed : 1048576^256 * 1000000 ≤ 1058866^256 * 82089 := by decide
  rw [show 4*(256*n)+5 = z+10 by omega]
  rw [Nat.mul_comm (1058866^256), Nat.mul_comm (1048576^256), ←Nat.pow_mul,
      ←Nat.pow_mul, Nat.mul_comm n 256] at f
  exact chain f fixed (Nat.pow_pos (by decide))

/-- A finite rational upper bound on the residual fraction left by k draws. -/
theorem uncovered (k : Nat) (hk : 2 ≤ k) :
    (2*k+2-5)^k * 1000000 ≤ (2*k+2)^k * 82089 := by
  have ident (y : Nat) : y*(2*y+11) + 5 = (y+5)*(2*y+1) := by grind
  have h : (2*k+2-5)*(4*k+5) ≤ (2*k+2)*(4*k-5) := by
    have e := ident (2*k+2-5)
    rw [show 2*(2*k+2-5)+11 = 4*k+5 by omega, show 2*k+2-5+5 = 2*k+2 by omega,
        show 2*(2*k+2-5)+1 = 4*k-5 by omega] at e
    omega
  have p := ratio_pow k h
  have many := refine_many k 8 hk
  have r := rational k hk
  exact chain (chain p many (Nat.pow_pos (by omega))) r (Nat.pow_pos (by omega))

end Walras.Menus.Tail
