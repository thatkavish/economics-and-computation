module
public import Walras.Menus.Log
public import Walras.Menus.Barrier

@[expose] public section
namespace Walras.Menus
open PublicGoods Plan

theorem close_until_viable {V G : Type} [DecidableEq G]
    (P : List V) (s : V → G → Nat) (T : Nat) (U : List G) :
    ∃ N : List G, N ⊆ U ∧ viable s P N T ∧
      ∀ j, demand s P N j ≤ demand s P U j + U.length*T := by
  by_cases ok : viable s P U T
  · exact ⟨U,List.Subset.refl _,ok,fun _ => Nat.le_add_right ..⟩
  unfold viable at ok
  obtain ⟨x,hx,loss⟩ : ∃ x ∈ U, demand s P (U.erase x) x ≤ T := by
    apply Classical.byContradiction
    intro h
    exact ok (fun x hx => Nat.lt_of_not_ge (fun he => h ⟨x,hx,he⟩))
  obtain ⟨N,sub,v,h⟩ := close_until_viable P s T (U.erase x)
  refine ⟨N,sub.trans List.erase_subset,v,fun j => ?_⟩
  have d := close_one s P U x [] j
  simp only [List.append_nil] at d
  unfold demand at loss
  have b := Nat.le_trans
    (List.length_filter_le (PublicGoods.wants s [] j) (P.filter (PublicGoods.wants s (U.erase x) x))) loss
  have e : (U.erase x).length+1=U.length := by
    rw [List.length_erase_of_mem hx]
    have := List.length_pos_of_mem hx
    omega
  have q : U.length*T = (U.erase x).length*T + T := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,e]
  have hi := h j
  change demand s (P.filter (PublicGoods.wants s (U.erase x) x)) [] j ≤ T at b
  omega
termination_by U.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  have := List.length_pos_of_mem hx
  omega

theorem harmonic_ratio (n : Nat) (hn : 10 ≤ n) :
    10000*harmonic n ≤ 2929*n*fac n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    let i := 10+k
    have hi : 10 ≤ i := by unfold i; omega
    change 10000 * harmonic (i+1) ≤ 2929*(i+1)*fac (i+1)
    have hh : 10000 * harmonic i ≤ 2929*i*fac i := ih (by omega)
    rw [harmonic,fac]
    have a := Nat.mul_le_mul_right (i+1) hh
    have b := Nat.mul_le_mul_right (fac i) (show 10000 ≤ 2929*(i+1) by omega)
    grind

private theorem arithmetic (g T K n : Nat) (hk : 9 ≤ K) (hn : n=K+1)
    (wide : 3*2^n ≤ 4*(slots n - g)) :
    sharpFee g T n ≤ 2613*K^2*T/1000 := by
  have f := harmonic_ratio n (by omega)
  have a : 10000 * (n * fac n + harmonic n) ≤ 12929*n*fac n := by grind
  have b : 9*n ≤ 10*K := by omega
  have c := Nat.mul_le_mul (Nat.mul_le_mul wide b)
    (Nat.le_trans (Nat.mul_le_mul_left 9 a)
      (show 9*(12929*n*fac n) ≤ 12929*(10*K)*fac n by
        have := Nat.mul_le_mul_right (12929*fac n) b
        grind))
  have p := Nat.mul_le_mul_left (4911*T) c
  have q := Nat.mul_le_mul_right
    (T*(slots n-g)*K*K*fac n)
    (show 4911*4*10*12929*10 ≤ 3*9*9*10000*4*2613 by decide)
  unfold sharpFee optimizedFee
  apply Nat.div_le_div_right
  apply Nat.div_le_of_le_mul
  unfold numerator denominator
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*9*9*10000 by decide)
  rw [Nat.pow_two]
  grind

/-- In the bit length of twice the number of goods, use a fixed
    coefficient 2613/1000 for all profiles. -/
theorem uniform_threshold {V G : Type} [DecidableEq G] (P : List V) (U : List G)
    (s : V → G → Nat) (t u : Nat) (ht : 2 ≤ t)
    (hu : 2613*((2*U.length).log2+1)^2*(t-1)/1000 < u) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
      (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
      ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  let K := (2*U.length).log2+1
  have width : 2*U.length < 2^K := Nat.lt_log2_self
  by_cases big : 9 ≤ K
  · have size := slots_width (K+1)
    rw [Nat.pow_succ] at size
    have positive : 0 < 2^K := Nat.pow_pos (by decide)
    have tiny : 0 < K := by omega
    have high : 2 ≤ 2^K := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      rw [hk,Nat.pow_succ]
      have := Nat.pow_pos (n:=k) (by decide : 0 < 2)
      omega
    have wide : 3*2^(K+1) ≤ 4*(slots (K+1)-U.length) := by
      rw [Nat.pow_succ]
      have even : 2*(U.length+1) ≤ 2^K := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        rw [hk,Nat.pow_succ] at width ⊢
        omega
      omega
    apply sharp_threshold P U s t u (K+1) ht
    · rw [Nat.pow_succ]; omega
    · exact Nat.lt_of_le_of_lt (arithmetic _ _ K _ big rfl wide) hu
  have small : ∀ k : Fin 9, 2^k.val ≤ 4*k.val^2+1 := by decide +kernel
  have e : 2^K ≤ 4*K^2+1 := small ⟨K,by omega⟩
  have bound : U.length * (t-1) ≤ 2613*K^2*(t-1)/1000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    have := Nat.mul_le_mul_right (t-1) (show U.length*1000 ≤ 2613*K^2 by omega)
    grind
  obtain ⟨N,sub,v,h⟩ := close_until_viable P s (t-1) U
  refine ⟨N,viable_nodup v,sub,fun x hx => ?_,fun j hj _ => ?_⟩
  · have := v x hx
    omega
  · have hi := h j
    rw [offered_zero s P hj,Nat.zero_add] at hi
    exact Nat.lt_of_le_of_lt (Nat.le_trans hi bound) hu

end Walras.Menus
