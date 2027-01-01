module
public import Walras.Menus.Prefix
public import Walras.Menus.Power
public import Walras.Menus.Bridge

@[expose] public section

/-! A deterministic prefix-coverage lemma. At most q voters can beat the
target on any fixed good. A greedy choice covers a fraction a/b of remaining
targets each time. We permit duplicates in a committee as elsewhere. -/
namespace Walras.Menus.Greedy

open Prefix PublicGoods
variable {V G : Type} {P : List V} {U : List G} {r : V → G → Nat}
  {w : G → Nat} {b a q : Nat} {d : V → Nat}

def unmet (r : V → G → Nat) (d : V → Nat) (M : List G) (v : V) : Bool :=
  decide (0 < d v) && M.all (fun x => decide (r v x < d v))

theorem unmet_iff {v : V} {M : List G} :
    unmet r d M v = true ↔ 0 < d v ∧ ∀ x ∈ M, r v x < d v := by
  simp [unmet,List.all_eq_true]

/-- Choose a target score at the quantile, including all ties. -/
private theorem choose_score (U : List G) (r w : G → Nat) (a b : Nat) :
    ∃ s : Nat, (0 < s → a * total U w ≤
      b * total U (fun x => if s ≤ r x then w x else 0)) ∧
      ∀ j ∈ U, s < r j → b * pref U r w j < a * total U w := by
  rcases extremal U (fun x => total U r - r x)
      (fun j => a * total U w ≤ b * pref U r w j) with h | ⟨x,hx,hp,hh⟩
  · exact ⟨0,by simp,fun j hj _ => Nat.lt_of_not_ge (h j hj)⟩
  refine ⟨r x,fun _ => hp,?_⟩
  intro j hj hgt
  apply Nat.lt_of_not_ge
  intro he
  have := hh j hj he
  have rx := term hx r
  have rj := term hj r
  omega

private theorem single (U : List G) (r : V → G → Nat) (d : V → Nat) (w : G → Nat)
    (v : V) (h : 0 < d v → a * total U w ≤
      b * total U (fun x => if d v ≤ r v x then w x else 0)) :
    b * total U (fun x => if unmet r d [x] v then w x else 0) ≤
      (b-a) * total U w := by
  by_cases hv : 0 < d v
  · have s := h hv
    have he : total U (fun x => if unmet r d [x] v then w x else 0) +
        total U (fun x => if d v ≤ r v x then w x else 0) = total U w := by
      rw [←add_total]
      congr 1
      funext x
      simp only [unmet_iff,List.forall_mem_singleton,hv,true_and]
      split <;> split <;> omega
    have hh := congrArg (fun n => b*n) he
    rw [Nat.mul_add] at hh
    rw [Nat.sub_mul]
    omega
  · simp [unmet,hv,constant]

theorem to_targets (U : List G) (r : V → G → Nat) (w : G → Nat) (a b : Nat) :
    ∃ d : V → Nat, (∀ v, b * total U (fun x => if unmet r d [x] v then w x else 0)
        ≤ (b-a)*total U w) ∧
      ∀ j ∈ U, ∀ v, d v < r v j → b * pref U (r v) w j < a * total U w := by
  let d := fun v => (choose_score U (r v) w a b).choose
  have hd (v : V) := (choose_score U (r v) w a b).choose_spec
  exact ⟨d,fun v => single U r d w v (hd v).1, fun j hj v => (hd v).2 j hj⟩

theorem one (P : List V) (positive : 0 < total U w)
    (rate : ∀ v, b * total U (fun x => if unmet r d [x] v then w x else 0)
        ≤ (b-a)*total U w) :
    ∃ x ∈ U, b * (P.filter (unmet r d [x])).length ≤ (b-a) * P.length := by
  let f := fun x => b * (P.filter (unmet r d [x])).length
  rcases extremal U f (fun _ => True) with h | ⟨x,hx,_,hmin⟩
  · cases U with
    | nil => simp at positive
    | cons x xs => exact (h x (by simp) trivial).elim
  refine ⟨x,hx,?_⟩
  have ub : total U (fun x => w x * f x) ≤ (b-a)*P.length*total U w := by
    have eq (x : G) : w x * f x =
        b * total P (fun v => if unmet r d [x] v then w x else 0) := by
      unfold f
      rw [←as_count, Nat.mul_left_comm, ←factor P (w x)]
      congr 2
      funext v
      split <;> simp
    simp only [eq]
    rw [factor,exchange U P (fun x v => if unmet r d [x] v then w x else 0), ←factor]
    rw [show (b-a)*P.length*total U w = P.length*((b-a)*total U w) by grind,
      ←constant]
    exact total_mono (fun v _ => rate v)
  apply Nat.le_of_mul_le_mul_right _ positive
  apply Nat.le_trans _ ub
  rw [←factor]
  apply total_mono
  intro y hy
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (hmin y hy trivial)

theorem many (P : List V) (k : Nat) (positive : 0 < total U w)
    (rate : ∀ v, b * total U (fun x => if unmet r d [x] v then w x else 0)
        ≤ (b-a)*total U w) :
    ∃ M : List G, M ⊆ U ∧ M.length ≤ k ∧
      b^k * (P.filter (unmet r d M)).length ≤ (b-a)^k * P.length := by
  induction k generalizing P with
  | zero => exact ⟨[],by simp,by simp,by simpa using List.length_filter_le (unmet r d []) P⟩
  | succ k ih =>
    obtain ⟨x,hx,hstep⟩ := one P positive rate
    obtain ⟨M,sub,cap,rec⟩ := ih (P.filter (unmet r d [x]))
    refine ⟨x::M,List.cons_subset.mpr ⟨hx,sub⟩,by simpa,?_⟩
    have e : (P.filter (unmet r d [x])).filter (unmet r d M) =
        P.filter (unmet r d (x::M)) := by
      rw [List.filter_filter]
      congr 1
      funext v
      simp only [unmet,List.all_cons,List.all_nil,Bool.and_true]
      grind
    rw [e] at rec
    have h1 := Nat.mul_le_mul_left b rec
    have h2 := Nat.mul_le_mul_left ((b-a)^k) hstep
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

private theorem demand_union (P : List V) (M R : List G) (j : G) (d : V → Nat)
    (bad : V → Bool) (h : ∀ v, d v < r v j → bad v = true) :
    demand r P (M++R) j ≤ (P.filter bad).length + demand r (P.filter (unmet r d M)) R j := by
  unfold demand
  rw [List.filter_filter, ←as_count, ←as_count, ←as_count, ←add_total]
  apply total_mono
  intro v _
  simp only [Bool.and_eq_true, wants_iff,List.forall_mem_append,unmet_iff]
  have hv := h v
  split
  · next yes =>
    by_cases hx : d v < r v j
    · simp [hv hx]
    · have hl : 0 < d v := by omega
      have hh : ∀ x ∈ M, r v x < d v := fun x hx' => Nat.lt_of_lt_of_le
        (yes.2.1 x hx') (Nat.le_of_not_gt hx)
      rw [ite_eq_left (show (0 < r v j ∧ ∀ x ∈ R, r v x < r v j) ∧
        (0 < d v ∧ ∀ x ∈ M, r v x < d v) from ⟨⟨yes.1,yes.2.2⟩,hl,hh⟩)]
      omega
  · omega

/-- One recursive stage. R is free to depend on the entire residual profile. -/
theorem stage [DecidableEq G] (r : V → G → Nat)
    (nd : U.Nodup) (hne : U ≠ []) (hp : q < P.length)
    (hfrac : a*P.length < b*(q+1)) (k : Nat) :
    ∃ (M : List G) (W : List V), M ⊆ U ∧ M.length ≤ k ∧
      b^k * W.length ≤ (b-a)^k * P.length ∧
      ∀ R : List G, ∀ j ∈ U, demand r P (M++R) j ≤ q + demand r W R j := by
  obtain ⟨w,positive,shorts⟩ := weights nd hne hp hfrac r
  obtain ⟨d,rate,good⟩ := to_targets U r w a b
  obtain ⟨M,sub,len,res⟩ := many P k positive rate
  refine ⟨M,P.filter (unmet r d M),sub,len,res,?_⟩
  intro R j hj
  apply Nat.le_trans _ (Nat.add_le_add_right (shorts j hj) _)
  exact demand_union P M R j d _ (fun v hv => decide_eq_true (good j hj v hv))

end Walras.Menus.Greedy
