module
public import Walras.Statement

@[expose] public section

/-!
A divide-and-conquer proof of the general transfer from approximate committees
to stable menus. A block that fails to stop returns a list of displaced voters.
Its invariant tests the old and new menus after adding *any* fixed outside menu.
This allows the two halves to be composed without reasoning about timestamps.
-/
namespace Walras.PublicGoods
variable {V G : Type} {r : V → G → Nat} {vs : List V} {M N : List G} {x j : G}

theorem wants_iff {v : V} : wants r M j v = true ↔
    0 < r v j ∧ ∀ y ∈ M, r v y < r v j := by simp [wants, List.all_eq_true]

theorem offered_zero (r : V → G → Nat) (vs : List V) (h : j ∈ M) :
    demand r vs M j = 0 := by
  unfold demand
  rw [List.filter_eq_nil_iff.mpr (by
    intro v _ hv
    exact Nat.lt_irrefl _ ((wants_iff.mp hv).2 j h))]
  rfl

private theorem length_mono (a b : V → Bool) (vs : List V)
    (h : ∀ v, a v = true → b v = true) :
    (vs.filter a).length ≤ (vs.filter b).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.filter_cons]
    split <;> split <;> grind

theorem demand_anti (r : V → G → Nat) (vs : List V) (j : G) (h : M ⊆ N) :
    demand r vs N j ≤ demand r vs M j := by
  apply length_mono
  intro v hv
  obtain ⟨ha,hb⟩ := wants_iff.mp hv
  exact wants_iff.mpr ⟨ha,fun y hy => hb y (h hy)⟩

private theorem count_split (a b c d : V → Bool) (vs : List V)
    (h : ∀ v, a v = true → b v = true ∨ (c v = true ∧ d v = true)) :
    (vs.filter a).length ≤ (vs.filter b).length + ((vs.filter c).filter d).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.filter_filter] at ih
    by_cases ha : a v = true <;> by_cases hb : b v = true <;>
      by_cases hc : c v = true <;> by_cases hd : d v = true <;>
      simp [ha,hb,hc,hd] <;> first | omega | grind

/-- The receipt inequality compares both menus after adding the same arbitrary Q. -/
def Receipt (r : V → G → Nat) (vs lost : List V) (M N : List G) : Prop :=
  ∀ (Q : List G) (j : G),
  demand r vs (N ++ Q) j ≤ demand r vs (M ++ Q) j + demand r lost Q j

variable [DecidableEq G]

theorem close_one (r : V → G → Nat) (vs : List V) (M : List G) (x : G) :
    Receipt r vs (vs.filter (wants r (M.erase x) x)) M (M.erase x) := by
  intro Q j
  apply count_split
  intro v hv
  obtain ⟨pos,hall⟩ := wants_iff.mp hv
  by_cases h : r v x < r v j
  · left
    refine wants_iff.mpr ⟨pos, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hm | hq
    · by_cases he : y = x
      · exact he ▸ h
      · exact hall y (List.mem_append.mpr (.inl ((List.mem_erase_of_ne he).mpr hm)))
    · exact hall y (List.mem_append.mpr (.inr hq))
  · right
    constructor
    · refine wants_iff.mpr ⟨by omega, ?_⟩
      exact fun y hy => Nat.lt_of_lt_of_le (hall y (List.mem_append.mpr (.inl hy))) (by omega)
    · exact wants_iff.mpr ⟨pos,fun y hy => hall y (List.mem_append.mpr (.inr hy))⟩

theorem viable_nodup {T : Nat} (h : viable r vs M T) : M.Nodup := by
  have aux : ∀ j ∈ M, j ∉ M.erase j := by
    intro j hj hm
    have := h j hj
    rw [offered_zero _ _ hm] at this
    omega
  clear h
  induction M with
  | nil => simp
  | cons x M ih =>
    refine List.nodup_cons.mpr ⟨by simpa using aux x (by simp), ih ?_⟩
    intro j hj hm
    by_cases he : j = x
    · subst j
      exact aux x (by simp) (by simpa)
    · apply aux j (by simp [hj])
      rw [List.erase_cons_tail (by simp [Ne.symm he])]
      exact List.mem_cons.mpr (.inr hm)

omit [DecidableEq G] in
theorem compose {R Q : List G} {a b : List V}
    (h : Receipt r vs a M N) (k : Receipt r vs b (N ++ R) Q) :
    Receipt r vs (a ++ b) M Q := by
  intro F j
  have h1 := h F j
  have h2 := k F j
  have hs : N ++ F ⊆ (N ++ R) ++ F := by
    intro y hy
    simp only [List.mem_append] at *
    grind
  have h3 := demand_anti r vs j hs
  have hadd : demand r (a ++ b) F j = demand r a F j + demand r b F j := by
    simp [demand]
  rw [hadd]
  omega

/-- The ordinary committee problem imposes no minimum usage requirement. -/
def CommitteeBound (r : V → G → Nat) (gs : List G) (C : Nat) : Prop :=
  ∀ (votes : List V) (k : Nat), ∃ R : List G, R ⊆ gs ∧ R.length ≤ k ∧
    ∀ j ∈ gs, (k+1) * demand r votes R j ≤ C * votes.length

private theorem budget_step (k n a b c s : Nat)
    (left : 2*k*(b+2^n) ≤ 2*k*a + n*2^n)
    (right : 2*k*(c+2^n) ≤ 2*k*(b+s) + n*2^n)
    (hs : k*s ≤ 2^n) :
    2*k*(c+2^(n+1)) ≤ 2*k*a + (n+1)*2^(n+1) := by
  rw [Nat.pow_succ]
  grind

private theorem opposition_step (k n t C d h : Nat) (hk : 0 < k)
    (hs : h ≤ 2^n*t) (hc : (2^n/k+1)*d ≤ C*h) : d ≤ C*k*t := by
  have ht := Nat.lt_mul_div_succ (2^n) hk
  apply Nat.le_of_mul_le_mul_left (c := 2^n/k+1) _ (Nat.succ_pos _)
  have he := Nat.mul_le_mul_left C (Nat.mul_le_mul_right t (Nat.le_of_lt ht))
  have hl := Nat.mul_le_mul_left C hs
  exact Nat.le_trans hc (Nat.le_trans hl (by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using he))

/-- A block either stops with bounded opposition, or completes 2^n closures.
If it completes, it returns its full cost and a composable list of losses. -/
theorem repair_block {C T K : Nat} {gs : List G}
    (comm : CommitteeBound r gs C) (vs : List V) (hk : 0 < K)
    (n : Nat) (M : List G) (hm : M ⊆ gs) :
    (∃ Z : List G, Z ⊆ gs ∧ viable r vs Z T ∧
       ∀ j ∈ gs, demand r vs Z j ≤ demand r vs M j + n*(C*K*T)) ∨
    (∃ N : List G, ∃ lost : List V, N ⊆ gs ∧ lost.length ≤ 2^n*T ∧
       2*K*(N.length+2^n) ≤ 2*K*M.length + n*2^n ∧ Receipt r vs lost M N) := by
  induction n generalizing M with
  | zero =>
    by_cases hf : viable r vs M T
    · exact .inl ⟨M, hm, hf, by simp⟩
    · unfold viable at hf
      simp only [Classical.not_forall, Nat.not_lt] at hf
      obtain ⟨x,hx,hsmall⟩ := hf
      refine .inr ⟨M.erase x, vs.filter (wants r (M.erase x) x), List.erase_subset.trans hm,
        by simpa [demand] using hsmall, ?_, close_one r vs M x⟩
      have hp := List.length_pos_of_mem hx
      simp [List.length_erase_of_mem hx, Nat.sub_add_cancel hp]
  | succ n ih =>
    rcases ih M hm with ⟨Z,hz,hf,hb⟩ | ⟨N,a,hn,ha,hl,hfirst⟩
    · refine .inl ⟨Z,hz,hf,?_⟩
      intro j hj
      have := hb j hj
      rw [Nat.succ_mul]
      omega
    obtain ⟨R,hr,hsize,hquality⟩ := comm a (2^n/K)
    rcases ih (N ++ R) (List.append_subset.mpr ⟨hn,hr⟩) with
      ⟨Z,hz,hf,hb⟩ | ⟨P,b,hp,hb,hh,hsecond⟩
    · refine .inl ⟨Z,hz,hf,?_⟩
      intro j hj
      have h1 := hb j hj
      have h2 := hfirst R j
      have h3 := demand_anti r vs j (List.subset_append_left M R)
      have h4 := opposition_step K n T C _ _ hk ha (hquality j hj)
      rw [Nat.succ_mul]
      omega
    · refine .inr ⟨P,a++b,hp,?_,?_,compose hfirst hsecond⟩
      · rw [List.length_append, Nat.pow_succ]
        grind
      · rw [List.length_append] at hh
        apply budget_step K n M.length N.length P.length R.length hl hh
        exact Nat.le_trans (Nat.mul_le_mul_left K hsize)
          (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)

/-- A constant committee bound yields the public-menu theorem with the same
constant times the square of the bit length of twice the goods count. -/
theorem from_committee (C : Nat)
    (comm : ∀ {V G : Type} (r : V → G → Nat) (gs : List G), CommitteeBound r gs C) :
    MenuTarget C := by
  intro V G inst vs gs r T
  let L := (2*gs.length).log2 + 1
  have hk : 0 < L := Nat.succ_pos _
  have ht : 2*gs.length < 2^L := Nat.lt_log2_self
  rcases repair_block (T:=T) (comm r gs) vs hk L gs (List.Subset.refl gs) with
    ⟨M,hm,hf,hb⟩ | ⟨N,a,_,_,hcost,_⟩
  · refine ⟨M,viable_nodup hf,hm,hf,?_⟩
    intro j hj
    simpa only [offered_zero r vs hj,Nat.zero_add] using hb j hj
  · have hlt := Nat.mul_lt_mul_of_pos_left ht hk
    have hn : 0 ≤ 2 * L * N.length := Nat.zero_le _
    grind

end Walras.PublicGoods
