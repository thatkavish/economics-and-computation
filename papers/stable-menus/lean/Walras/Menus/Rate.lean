module
public import Walras.Menus.Greedy

@[expose] public section

/-! A self-contained rational committee bound. We use 5/7 for the first
seat allocation and 5/(2k+2) for the prefix threshold on those k seats.
The choice of denominators makes all rounding errors one-sided. -/
namespace Walras.Menus
open PublicGoods

variable {G V : Type} {U : List G} {P : List V}

private theorem residual {k m n : Nat} (hk : 2 ≤ k)
    (stage : (2*k+2)^k * m ≤ (2*k+2-5)^k * n) : 1000000*m ≤ 82089*n := by
  have t := Nat.mul_le_mul_right n (Tail.uncovered k hk)
  have s := Nat.mul_le_mul_left 1000000 stage
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (by omega : 0 < 2*k+2))
  grind

private theorem combine {K k n m q D E : Nat}
    (h : 5*(K+1) ≤ 7*(k+1)) (h' : 2*(K+1) ≤ 7*(K-k+1))
    (c : (2*k+2)*q ≤ 5*n) (s : 1000000*m ≤ 82089*n)
    (rec : 1000*(K-k+1)*E ≤ 4911*m) (tot : D ≤ q+E) :
    1000*(K+1)*D ≤ 4911*n := by
  have cq : 2*(K+1)*q ≤ 7*n := by
    have := Nat.mul_le_mul_right q h
    grind
  have ce : 2000*(K+1)*E ≤ 7*4911*m := by
    have := Nat.mul_le_mul_right E h'
    grind
  have := Nat.mul_le_mul_left (1000*(K+1)) tot
  grind

private theorem raw_committee [DecidableEq G] (r : V → G → Nat)
    (nd : U.Nodup) (P : List V) (K : Nat) :
    ∃ M : List G, M ⊆ U ∧ M.length ≤ K ∧
      ∀ j ∈ U, 1000*(K+1)*demand r P M j ≤ 4911*P.length := by
  induction K using Nat.strongRecOn generalizing P with
  | ind K ih =>
    by_cases trivial : K ≤ 3 ∨ P.length = 0 ∨ U = []
    · refine ⟨[],by simp,by simp,?_⟩
      intro j hj
      have hd : demand r P [] j ≤ P.length := List.length_filter_le _ _
      rcases trivial with h | h | h
      · have := Nat.mul_le_mul_right (demand r P [] j) h
        grind
      · simp [show demand r P [] j = 0 by omega]
      · simp [h] at hj
    let k := 5*(K+1)/7
    have hK : 3 < K := Nat.lt_of_not_ge (fun h => trivial (.inl h))
    have hp : 0 < P.length := Nat.pos_of_ne_zero (fun h => trivial (.inr (.inl h)))
    have hne : U ≠ [] := fun h => trivial (.inr (.inr h))
    have hk : 2 ≤ k := by unfold k; omega
    have hk' : k ≤ K := by unfold k; omega
    let q := 5*P.length/(2*k+2)
    have hb : 0 < 2*k+2 := by omega
    have small : q < P.length := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      rw [Nat.mul_comm P.length]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    have frac : 5*P.length < (2*k+2)*(q+1) := Nat.lt_mul_div_succ _ hb
    obtain ⟨M,W,sub,len,rest,stage⟩ := Greedy.stage r nd hne small frac k
    obtain ⟨R,sub',len',rec⟩ := ih (K-k) (by omega) W
    refine ⟨M++R,List.append_subset.mpr ⟨sub,sub'⟩,by rw [List.length_append]; omega,?_⟩
    intro j hj
    exact combine (by unfold k; omega) (by unfold k; omega) (Nat.mul_div_le _ _)
      (residual hk rest) (rec j hj) (stage R j hj)

/-- Fully checked, finite statement for the coefficient 4.911. -/
theorem committee_4911 [DecidableEq G] (r : V → G → Nat)
    (U : List G) (P : List V) (K : Nat) :
    ∃ M : List G, M ⊆ U ∧ M.length ≤ K ∧
      ∀ j ∈ U, 1000*(K+1)*demand r P M j ≤ 4911*P.length := by
  obtain ⟨X,nd,eq⟩ := simple_list U
  obtain ⟨M,s,l,d⟩ := raw_committee r nd P K
  exact ⟨M,fun {x} hx => (eq x).mp (s hx),l,fun j hj => d j ((eq j).mpr hj)⟩

end Walras.Menus
