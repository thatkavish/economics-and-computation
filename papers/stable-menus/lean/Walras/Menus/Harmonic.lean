module
public import Walras.Menus.Join

@[expose] public section

/-!
A rational division of the path allowance. At height n+1, spend a fraction
2/(n+2) of the path allowance on the middle committee, and pass n/(n+2)
to its right child. All calculations use natural numbers, including floors.
-/
namespace Walras.Menus.Plan

def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

def harmonic : Nat → Nat
  | 0 => 0
  | n+1 => harmonic n * (n+1) + fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

-- A block of normalized cost x given real fee p/q uses floor(x q / p) seats.
theorem booked_floor (x p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    x < (x*q/p + 1)*(p/q + 1) := by
  have hx := Nat.lt_mul_div_succ (x*q) hp
  have hy := Nat.mul_le_mul_right (x*q/p+1) (Nat.le_of_lt (Nat.lt_mul_div_succ p hq))
  have h : x*q < (x*q/p+1)*(p/q+1)*q := by
    apply Nat.lt_of_lt_of_le hx
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hy
  exact Nat.lt_of_mul_lt_mul_right h

theorem path_floor (p q n : Nat) (hq : 0 < q) :
    2*p/(q*(n+2)) + p*n/(q*(n+2)) ≤ p/q := by
  have pos : 0 < n+2 := by omega
  apply (Nat.le_div_iff_mul_le hq).mpr
  apply Nat.le_of_mul_le_mul_right _ pos
  have h := Nat.add_le_add (Nat.div_mul_le_self (2*p) (q*(n+2)))
    (Nat.div_mul_le_self (p*n) (q*(n+2)))
  rw [Nat.mul_assoc, Nat.add_mul]
  apply Nat.le_trans h
  grind

def slots (n : Nat) := 2^n-1

theorem slots_width (n : Nat) : slots n + 1 = 2^n := by
  unfold slots
  have : 0 < 2^n := Nat.pow_pos (by decide)
  omega

theorem slots_next (n : Nat) : slots (n+1) = slots n+1+slots n := by
  have h := slots_width n
  have h' := slots_width (n+1)
  rw [Nat.pow_succ] at h'
  omega

/-- Clearing denominators makes the new coefficient exactly
(n+1) times the sum of n+1 and the (n+1)-st harmonic number. -/
private theorem step_cost (p q z n F h x y k : Nat)
    (left : 4*p*F*x ≤ q*z*n*(n*F+h))
    (right : 4*p*F*y ≤ q*(n+2)*z*(n*F+h))
    (mid : 2*p*k ≤ z*(q*(n+2))) :
    4*p*(F*(n+1))*(x+k+y) ≤ q*(z*2)*(n+1)*((n+1)*(F*(n+1))+(h*(n+1)+F)) := by
  have center := Nat.mul_le_mul_left (2*F) mid
  have total := Nat.mul_le_mul_left (n+1)
    (Nat.add_le_add (Nat.add_le_add left center) right)
  grind

private theorem cancel_right (p q z n F h y : Nat)
    (right : 4*(p*n)*F*y ≤ q*(n+2)*z*n*(n*F+h)) (he : n = 0 → y = 0) :
    4*p*F*y ≤ q*(n+2)*z*(n*F+h) := by
  by_cases zero : n = 0
  · simp [he zero]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero zero)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using right

/-- Exact integer scheduling result. A is the committee constant times the
maximum number displaced per deletion. p/q is the allowed path fee.
The product 4*n! clears the denominator of n(n+H_n)/4. -/
theorem harmonic_plan (A n p q : Nat) (hp : n = 0 ∨ 0 < p) (hq : 0 < q) :
    ∃ a : Plan, a.Valid (slots n) A (p/q) ∧
      4*p*fac n*a.spend (slots n) ≤ q*(A*2^n)*n*(n*fac n+harmonic n) := by
  induction n generalizing p q with
  | zero => exact ⟨empty,empty_valid _ _,by simp [slots, spend]⟩
  | succ n ih =>
    have pp : 0 < p := by omega
    obtain ⟨L,hl,cl⟩ := ih p q (.inr pp) hq
    have hq' : 0 < q*(n+2) := Nat.mul_pos hq (by omega)
    obtain ⟨R,hr,cr⟩ := ih (p*n) (q*(n+2))
      (by by_cases h : n = 0
          · exact .inl h
          · exact .inr (Nat.mul_pos pp (Nat.pos_of_ne_zero h))) hq'
    let k := A*2^n*(q*(n+2))/(2*p)
    let f := (2*p)/(q*(n+2))
    have he : n = 0 → R.spend (slots n) = 0 := by
      intro hn
      simp [hn, slots, spend]
    have right := cancel_right p q (A*2^n) n (fac n) (harmonic n) _ cr he
    have mid : 2*p*k ≤ A*2^n*(q*(n+2)) := Nat.mul_div_le _ _
    have booked : A*(slots n+1) < (k+1)*(f+1) := by
      rw [slots_width]
      exact booked_floor _ _ _ (by omega) hq'
    refine ⟨join L R (slots n) k f, ?_, ?_⟩
    · rw [slots_next]
      exact valid_join hl hr booked (path_floor _ _ _ hq)
    · rw [slots_next, spend_join, fac, harmonic, Nat.pow_succ, ← Nat.mul_assoc A]
      exact step_cost p q (A*2^n) n (fac n) (harmonic n) _ _ _ cl right mid

end Walras.Menus.Plan
