module
public import Walras.Menus.Sharp

@[expose] public section

/-! A direct statement in terms of g alone. There is no remaining height
choice or factorial in the displayed threshold. -/
namespace Walras.Menus
open Plan PublicGoods

private theorem harm_tail (m k u : Nat) (hm : harmonic m ≤ k*fac m) :
    (m+1)*harmonic (m+u) ≤ ((m+1)*k+u)*fac (m+u) := by
  induction u with
  | zero =>
    simp only [Nat.add_zero]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (m+1) hm
  | succ u ih =>
    rw [←Nat.add_assoc m u 1, harmonic, fac]
    have h := Nat.mul_le_mul_right (m+u+1) ih
    have hp := Nat.mul_le_mul_right (fac (m+u)) (show m+1 ≤ m+u+1 by omega)
    grind

theorem harm_dyadic {k n : Nat} (h : n < 2^k) :
    harmonic n ≤ k*fac n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at h
    simp [show n=0 by omega,harmonic]
  | succ k ih =>
    by_cases p : n < 2^k
    · have := ih p
      rw [Nat.succ_mul]
      omega
    let m := slots k
    have he : m+1 = 2^k := slots_width k
    have hm := ih (n:=m) (by omega)
    rw [Nat.pow_succ] at h
    have hu : n-m ≤ m+1 := by omega
    have hh := harm_tail m k (n-m) hm
    rw [show m+(n-m)=n by omega] at hh
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    apply Nat.le_trans hh
    rw [←Nat.mul_assoc, Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hu _)

private theorem width_height {L h g : Nat} (g0 : g+1 < 2^L)
    (h0 : L < 2^h) (lh : h ≤ L) (hp : 0 < h) :
    g < slots (L+h) ∧ (L+h < 2^(h+1)) ∧
    (L+h+h+1)*2^(L+h) ≤ (L+h+h+5)*(slots (L+h)-g) := by
  have nw : (g+1)*(L+1) ≤ 2^(L+h) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt g0) h0
  have hg : g+1 < 2^(L+h) := by
    have := Nat.mul_le_mul_left (g+1) (show 2 ≤ L+1 by omega)
    omega
  have sw := slots_width (L+h)
  refine ⟨by omega, by rw [Nat.pow_succ]; omega, ?_⟩
  have he : slots (L+h)-g+(g+1) = 2^(L+h) := by omega
  have hc := Nat.mul_le_mul_left (g+1) (show L+h+h+1 ≤ 4*L by omega)
  rw [←he,Nat.mul_add,show L+h+h+5=L+h+h+1+4 by omega, Nat.add_mul (L+h+h+1) 4]
  have nd : (g+1)*L ≤ slots (L+h)-g := by rw [Nat.mul_succ] at nw; omega
  rw [Nat.mul_comm (g+1) (L+h+h+1), Nat.mul_left_comm] at hc
  exact Nat.add_le_add_left (Nat.le_trans hc (Nat.mul_le_mul_left _ nd)) _

private theorem bits_le {n : Nat} (hn : 0 < n) : n.log2+1 ≤ n := by
  have bigger : n < 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ]
      by_cases n0 : n = 0
      · simp [n0]
      · have := ih (by omega); omega
  exact (Nat.log2_lt (by omega)).mpr bigger

private theorem clear_factors (A n h N d F H : Nat) (pos : 0 < d) (fp : 0 < F)
    (width : (n+h+1)*N ≤ (n+h+5)*d) (hh : H ≤ (h+1)*F) :
    (A*N)*n*(n*F+H) / (4*F*d) / 1000 ≤ A*n*(n+h+5) / 4000 := by
  rw [Nat.div_div_eq_div_mul]
  have divpos : 0 < 4*F*d*1000 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) fp) pos) (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4000)).mpr
  apply Nat.le_of_mul_le_mul_right _ divpos
  have hx : n*F+H ≤ (n+h+1)*F := by rw [Nat.add_assoc,Nat.add_mul]; omega
  have h1 := Nat.mul_le_mul_left (4000*(A*N)*n) hx
  have h2 := Nat.mul_le_mul_left (4000*A*n*F) width
  have h3 := Nat.mul_le_mul_left 4000
    (Nat.div_mul_le_self ((A*N)*n*(n*F+H)) (4*F*d*1000))
  grind

/-- Compute a sufficient fee using only two integer logarithms. -/
def logFee (g T : Nat) : Nat :=
  let L := (g+1).log2+1
  let h := L.log2+1
  (4911*T)*(L+h)*(L+h+h+5)/4000

theorem at_log_height (g T : Nat) :
    let L := (g+1).log2+1
    let h := L.log2+1
    g < slots (L+h) ∧ sharpFee g T (L+h) ≤ logFee g T := by
  intro L h
  obtain ⟨hg,nh,wh⟩ := width_height (g:=g) (L:=L) (h:=h) Nat.lt_log2_self
    Nat.lt_log2_self (bits_le (by unfold L; omega)) (by unfold h; omega)
  exact ⟨hg,clear_factors (4911*T) (L+h) h (2^(L+h)) (slots (L+h)-g)
    (fac (L+h)) (harmonic (L+h)) (by omega) (fac_pos _) wh (harm_dyadic nh)⟩

/-- A closed formula for every finite instance. -/
theorem log_threshold {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (s : V → G → Nat) (t u : Nat) (ht : 2 ≤ t)
    (hu : logFee U.length (t-1) < u) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
      (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
      ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  obtain ⟨hg,le⟩ := at_log_height U.length (t-1)
  exact sharp_threshold P U s t u _ ht hg (Nat.lt_of_le_of_lt le hu)

end Walras.Menus
