module
public import Std

@[expose] public section

/-!
Finite committees by squared excess and greedy covering.
Rank 0 is the outside option. Positive ranks are acceptable, higher is better.
The argument permits repeated voter records, repeated goods and tied ranks.
-/
namespace Walras.Committee
variable {V G A B : Type}

private def S (l : List A) (f : A → Nat) : Nat :=
  (l.map f).sum

@[simp] private theorem Snil (f : A → Nat) : S [] f = 0 := rfl
@[simp] private theorem Scons (a : A) (l : List A) (f : A → Nat) :
    S (a::l) f = f a + S l f := by simp [S]

private theorem Sadd (l : List A) (f g : A → Nat) :
    S l (fun a => f a + g a) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Scons, ih]; omega

private theorem Smul (l : List A) (f : A → Nat) (c : Nat) :
    S l (fun a => c * f a) = c * S l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [Scons, ih, Nat.mul_add]

private theorem Sconst (l : List A) (c : Nat) :
    S l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [Scons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem Sswap (l : List A) (r : List B) (f : A → B → Nat) :
    S l (fun a => S r (f a)) = S r (fun b => S l (fun a => f a b)) := by
  induction l with
  | nil => simp [Sconst]
  | cons a l ih => simp only [Scons, ih, Sadd]

private theorem Smono {l : List A} {f g : A → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : S l f ≤ S l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    simp only [Scons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem Sone (l : List A) (a : A) (ha : a ∈ l) (f : A → Nat) :
    f a ≤ S l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [Scons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

/-- Pick a best eligible element under a total preorder, or show none are eligible. -/
private theorem extremum (l : List A) (p : A → Prop) (R : A → A → Prop)
    (total : ∀ a b, R a b ∨ R b a)
    (trans : ∀ a b c, R a b → R b c → R a c) :
    (∀ a ∈ l, ¬p a) ∨ ∃ a ∈ l, p a ∧ ∀ b ∈ l, p b → R a b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons]
    have refl : R a a := (total a a).elim id id
    rcases ih with h | ⟨b, hb, hp, hm⟩
    · by_cases ha : p a
      · exact .inr ⟨a, by simp, ha, fun _ => refl, fun x hx px => (h x hx px).elim⟩
      · exact .inl ⟨ha, h⟩
    by_cases ha : p a ∧ R a b
    · exact .inr ⟨a, by simp, ha.1, fun _ => refl,
        fun x hx px => trans a b x ha.2 (hm x hx px)⟩
    · exact .inr ⟨b, by simp [hb], hp,
        fun pa => (total a b).resolve_left (fun ab => ha ⟨pa, ab⟩), hm⟩

/-- Truncated subtraction suffices for the squared excess estimate. -/
private theorem square_step (e a n : Nat) :
    (e+a-n)*(e+a-n) + 2*(n*e) ≤ e*e + 2*(e*a) + (a*a + 2*(n*n)) := by
  by_cases h : n ≤ e+a
  · have eq : e + a = e+a-n + n := (Nat.sub_add_cancel h).symm
    have sq := congrArg (fun x => x*x) eq
    have eq' := congrArg (fun x => n*x) eq
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm a e, Nat.mul_comm (e+a-n) n] at sq eq'
    omega
  · have he := Nat.mul_le_mul_left n (show e ≤ n by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : e+a ≤ n)]
    omega

private def mass (gs : List G) (r : G → Nat) (w : G → Nat) (j : G) :=
  S gs fun x => if r j ≤ r x then w x else 0

private def low (gs : List G) (r : G → Nat) (m : Nat) (w : G → Nat) (j : G) : Nat :=
  if m * mass gs r w j ≤ S gs w then 1 else 0

/-- All low prefixes lie inside one low prefix, including in the zero-weight case. -/
private theorem prefix_bound (gs : List G) (r w : G → Nat) (m : Nat) :
    S gs (fun j => w j * (m * low gs r m w j)) ≤ S gs w := by
  let p j := m * mass gs r w j ≤ S gs w
  rcases extremum gs p (fun a b => r a ≤ r b)
      (fun _ _ => Nat.le_total _ _) (fun _ _ _ => Nat.le_trans) with h | ⟨a, _, ha, hmin⟩
  · have h0 : S gs (fun j => w j * (m * low gs r m w j)) ≤ S gs (fun _ => 0) := by
      apply Smono
      intro j hj
      have hj' := h j hj
      unfold p at hj'
      simp [low,hj']
    simpa [Sconst] using Nat.le_trans h0 (by simp [Sconst] : S gs (fun _ => 0) ≤ S gs w)
  · apply Nat.le_trans _ ha
    unfold mass
    rw [← Smul]
    apply Smono
    intro j hj
    unfold low
    split
    next hp => simp [hmin j hj hp,Nat.mul_comm]
    next => simp

variable (vs : List V) (gs : List G) (r : V → G → Nat) (m : Nat)
private def gain (w : G → Nat) (j : G) :=
  S vs fun v => m * low gs (r v) m w j

private theorem weighted (w : G → Nat) :
    S gs (fun j => w j * gain vs gs r m w j) ≤ vs.length * S gs w := by
  unfold gain
  rw [← Sconst vs (S gs w)]
  simp only [← Smul]
  rw [Sswap gs vs (fun j v => w j * (m * low gs (r v) m w j))]
  exact Smono fun v _ => prefix_bound gs (r v) w m

/-- Number of rounds in which the prefix through j has little weight. -/
private def bad (t : List (G → Nat)) (v : V) (j : G) :=
  S t fun w => low gs (r v) m w j

/-- Positive part of cumulative gain above the benchmark N per round. -/
private def excess (t : List (G → Nat)) (j : G) :=
  m * S vs (fun v => bad gs r m t v j) - t.length * vs.length

private def cost (t : List (G → Nat)) :=
  S gs fun j => excess vs gs r m t j * excess vs gs r m t j

private def err (n m : Nat) := m*n*(m*n)+2*(n*n)

private theorem per_good (t : List (G → Nat)) (w : G → Nat) (j : G) :
    excess vs gs r m (w::t) j * excess vs gs r m (w::t) j + 2*(vs.length * excess vs gs r m t j)
      ≤ excess vs gs r m t j * excess vs gs r m t j +
        2*(excess vs gs r m t j * gain vs gs r m w j) + err vs.length m := by
  have h : excess vs gs r m (w::t) j ≤
      excess vs gs r m t j + gain vs gs r m w j - vs.length := by
    simp only [excess, bad, gain, Scons, Sadd, Smul, List.length_cons, Nat.add_mul,
      Nat.one_mul,Nat.mul_add]
    omega
  have hg : gain vs gs r m w j ≤ m*vs.length := by
    rw [Nat.mul_comm, ← Sconst]
    apply Smono
    intro v _
    unfold low
    split <;> simp
  have hsq := Nat.mul_le_mul h h
  have hsq' := Nat.mul_le_mul hg hg
  have := square_step (excess vs gs r m t j) (gain vs gs r m w j) vs.length
  unfold err
  omega

/-- Taking the current excess as the next weights cancels the cross terms. -/
private theorem step_bound (t : List (G → Nat)) :
    cost vs gs r m (excess vs gs r m t :: t) ≤ cost vs gs r m t + gs.length * err vs.length m := by
  let w := excess vs gs r m t
  have h := Smono (l:=gs) fun j _ => per_good vs gs r m t w j
  rw [Sadd,Sadd,Sadd,Smul,Smul,Smul,Sconst] at h
  have hw := weighted vs gs r m w
  unfold cost
  unfold w at h hw
  omega

/-- A history of T rounds keeps all squared excesses bounded by O(T). -/
private theorem history (T : Nat) :
    ∃ t : List (G → Nat), t.length = T ∧ cost vs gs r m t ≤ T * (gs.length * err vs.length m) := by
  induction T with
  | zero => exact ⟨[], rfl, by simp [cost, excess, bad, Sconst]⟩
  | succ T ih =>
    obtain ⟨t,ht,h⟩ := ih
    refine ⟨excess vs gs r m t :: t, by simp [ht], ?_⟩
    rw [Nat.succ_mul]
    exact Nat.le_trans (step_bound vs gs r m t) (Nat.add_le_add_right h _)

/-- Stop once every excess is strictly less than half the number of rounds. -/
private theorem uniform_history :
    ∃ t : List (G → Nat), 0 < t.length ∧
      ∀ j ∈ gs, 2 * (m * S vs (fun v => bad gs r m t v j)) < t.length * (2*vs.length+1) := by
  let T := 4 * (gs.length * err vs.length m) + 1
  obtain ⟨t,ht,h⟩ := history vs gs r m T
  have hT : 0 < T := by unfold T; omega
  refine ⟨t,by omega,?_⟩
  intro j hj
  have hsq := Nat.le_trans (Sone gs j hj fun j => excess vs gs r m t j * excess vs gs r m t j) h
  have hlt := Nat.mul_lt_mul_of_pos_left (show 4 * (gs.length * err vs.length m) < T by unfold T; omega) hT
  rw [Nat.mul_left_comm T 4] at hlt
  have he : 2 * excess vs gs r m t j < T := by
    apply Nat.lt_of_not_ge
    intro hge
    have hx := Nat.mul_le_mul hge hge
    rw [Nat.mul_assoc 2, Nat.mul_left_comm (excess vs gs r m t j) 2] at hx
    omega
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm t.length 2]
  unfold excess at he
  omega

private theorem Sfilter (l : List A) (p : A → Bool) :
    S l (fun a => if p a then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp,ih,Nat.add_comm]

private theorem split_count (l : List A) (p : A → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp] <;> omega

variable (t : List (G → Nat))
private def target (v : V) (a : Nat) : Prop :=
  (0 < a → ∃ j ∈ gs, r v j = a ∧ 2 * bad gs r m t v j < t.length) ∧
    ∀ j ∈ gs, 2 * bad gs r m t v j < t.length → r v j ≤ a

private theorem choose_targets :
    ∃ d : V → Nat, ∀ v, target gs r m t v (d v) := by
  suffices H : ∀ v, ∃ a, target gs r m t v a from
    ⟨fun v => Classical.choose (H v), fun v => Classical.choose_spec (H v)⟩
  intro v
  let p j := 2 * bad gs r m t v j < t.length
  -- Find the highest rank among the frequently covered prefixes.
  rcases extremum gs p (fun a b => r v b ≤ r v a)
      (fun _ _ => Nat.le_total _ _) (fun _ _ _ h k => Nat.le_trans k h) with h | ⟨b, hb, hp, hm⟩
  · exact ⟨0, by simp, fun j hj pj => (h j hj pj).elim⟩
  · exact ⟨r v b, fun _ => ⟨b,hb,rfl,hp⟩,hm⟩

variable (d : V → Nat)
private def hit (x : G) (v : V) := decide (d v ≤ r v x)
private def below (w : G → Nat) (v : V) :=
  if m * S gs (fun x => if d v ≤ r v x then w x else 0) ≤ S gs w then 1 else 0

/-- Among voters with positive targets, a round exists in which a majority
    have target prefixes with more than a 1/m share of the weight. -/
private theorem good_round (ht : 0 < t.length)
    (hd : ∀ v, target gs r m t v (d v)) (hpos : ∀ v ∈ vs, 0 < d v) (hn : 0 < vs.length) :
    ∃ w ∈ t, 2 * S vs (below gs r m d w) < vs.length := by
  have few : ∀ v ∈ vs, 2 * S t (fun w => below gs r m d w v) < t.length := by
    intro v hv
    obtain ⟨j,_,he,hj⟩ := (hd v).1 (hpos v hv)
    unfold bad low mass at hj
    rw [he] at hj
    exact hj
  have h := Smono (l:=vs) (f:=fun v => 2 * S t (fun w => below gs r m d w v))
    (g:=fun _ => t.length-1) (fun v hv => by have := few v hv; omega)
  rw [Smul,Sconst,Sswap vs t (fun v w => below gs r m d w v)] at h
  apply Classical.byContradiction
  intro no
  have rev := Smono (l:=t) (f:=fun _ => vs.length) (g:=fun w => 2 * S vs (below gs r m d w))
    (fun w hw => Nat.le_of_not_gt fun hl => no ⟨w,hw,hl⟩)
  rw [Sconst,Smul,Nat.mul_comm t.length] at rev
  change vs.length * t.length ≤ 2 * S t (fun w => S vs (fun v => below gs r m d w v)) at rev
  have := Nat.mul_lt_mul_of_pos_left (show t.length-1 < t.length by omega) hn
  omega

/-- Sum the target prefix weights, then count the same incidences by good. -/
private theorem covers_many (w : G → Nat) (hw : 2 * S vs (below gs r m d w) < vs.length) :
    ∃ x ∈ gs, vs.length < 2*m * (vs.filter (hit r d x)).length := by
  let W := S gs w
  let f (v : V) (x : G) := w x * (if hit r d x v then 1 else 0)
  have hi (v : V) : W+1 ≤ m * S gs (f v) + (W+1) * below gs r m d w v := by
    have he : f v = fun x => if d v ≤ r v x then w x else 0 := by
      funext x
      by_cases h : d v ≤ r v x <;> simp [f,hit,h]
    rw [he]
    unfold below W
    split <;> simp <;> omega
  have h := Smono (l:=vs) fun v _ => hi v
  rw [Sconst,Sadd,Smul,Smul,Sswap vs gs f] at h
  apply Classical.byContradiction
  intro no
  have hx (x : G) (_ : x ∈ gs) :
      2*m * S vs (fun v => f v x) ≤ vs.length * w x := by
    unfold f
    rw [Smul, Sfilter, Nat.mul_left_comm,Nat.mul_comm vs.length]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_not_gt
    intro hlt
    exact no ⟨x,by assumption,hlt⟩
  have hs := Smono hx
  rw [Smul,Smul, Nat.mul_assoc] at hs
  have hb := Nat.mul_lt_mul_of_pos_left hw (Nat.succ_pos W)
  rw [Nat.mul_left_comm, Nat.mul_comm (W+1) vs.length] at hb
  change 2 * (m * S gs (fun x => S vs (fun v => f v x))) ≤ vs.length * W at hs
  change 2 * ((W+1) * S vs (below gs r m d w)) < vs.length * (W+1) at hb
  rw [Nat.mul_add vs.length W 1, Nat.mul_one] at hb h
  omega

private def unmet (M : List G) (v : V) :=
  decide (0 < d v) && M.all fun x => decide (r v x < d v)

/-- The product of the remaining count and (2m + steps) never increases. -/
private theorem greedy (ht : 0 < t.length)
    (hd : ∀ v, target gs r m t v (d v)) (n : Nat) :
    ∃ M : List G, (∀ x ∈ M, x ∈ gs) ∧ M.length ≤ n ∧
      (2*m+n) * (vs.filter (unmet r d M)).length ≤ 2*m * vs.length := by
  induction n with
  | zero =>
    exact ⟨[], by simp, by simp, Nat.mul_le_mul_left (2*m) (List.length_filter_le _ _)⟩
  | succ n ih =>
    obtain ⟨M,hM,hl,h⟩ := ih
    let u := vs.filter (unmet r d M)
    by_cases hu : u.length = 0
    · refine ⟨M,hM,by omega,?_⟩
      change (2*m+n.succ) * u.length ≤ _
      simp [hu]
    have hp : ∀ v ∈ u, 0 < d v := by
      intro v hv
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hv).2).1
    obtain ⟨w,_,hw⟩ := good_round u gs r m t d ht hd hp (by omega)
    obtain ⟨x,hx,hcov⟩ := covers_many u gs r m d w hw
    refine ⟨x::M, by simp [hx]; exact hM, by simp; omega, ?_⟩
    have he : vs.filter (unmet r d (x::M)) = u.filter (fun v => !hit r d x v) := by
      unfold u
      rw [List.filter_filter]
      congr 1
      funext v
      by_cases h : d v ≤ r v x
      · simp [unmet,hit,h,Nat.not_lt_of_ge h]
      · simp [unmet,hit,h,Nat.lt_of_not_ge h]
    rw [he]
    apply Nat.le_trans _ h
    change _ ≤ (2*m+n) * u.length
    have hs := split_count u (hit r d x)
    have eq := congrArg (fun a => (2*m+n)*a) hs
    rw [Nat.mul_add, Nat.add_mul (2*m) n (u.filter (hit r d x)).length] at eq
    rw [← Nat.add_assoc,Nat.add_mul (2*m+n) 1,Nat.one_mul]
    omega

/-- Two greedy passes leave at most one quarter of the voters unmet.
    For each good, the count above target is bounded separately. -/
private theorem stage (hm : 0 < m) :
    ∃ M : List G, ∃ d : V → Nat, (∀ x ∈ M, x ∈ gs) ∧ M.length ≤ 4*m ∧
      4 * (vs.filter (unmet r d M)).length ≤ vs.length ∧
      ∀ j ∈ gs, m * (vs.filter fun v => decide (d v < r v j)).length ≤ 2 * vs.length := by
  obtain ⟨t,ht,h⟩ := uniform_history vs gs r m
  obtain ⟨d,hd⟩ := choose_targets (V:=V) gs r m t
  obtain ⟨M,hM,hl,h1⟩ := greedy vs gs r m t d ht hd (2*m)
  let u := vs.filter (unmet r d M)
  obtain ⟨P,hP,hp,h2⟩ := greedy u gs r m t d ht hd (2*m)
  have he : vs.filter (unmet r d (M++P)) = u.filter (unmet r d P) := by
    unfold u
    rw [List.filter_filter]
    congr 1
    funext v
    simp [unmet,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
  have half {a b : Nat} (hab : (2*m+2*m)*a ≤ 2*m*b) : 2*a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m by omega)
    rw [← Nat.mul_assoc, Nat.mul_two]
    exact hab
  refine ⟨M++P, d, fun x hx => (List.mem_append.mp hx).elim (hM x) (hP x),
    by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [he]
    have h1' : 2*u.length ≤ vs.length := half h1
    have := half h2
    omega
  intro j hj
  have pt (v : V) (_ : v ∈ vs) :
      t.length * (if decide (d v < r v j) then 1 else 0) ≤ 2 * bad gs r m t v j := by
    split
    next hx =>
      rw [Nat.mul_one]
      exact Nat.le_of_not_gt fun hl => Nat.not_le_of_gt (of_decide_eq_true hx) ((hd v).2 j hj hl)
    next => simp
  have hh := Smono pt
  rw [Smul,Smul,Sfilter] at hh
  have hi := Nat.mul_le_mul_left m hh
  rw [Nat.mul_left_comm m 2,Nat.mul_left_comm m t.length] at hi
  apply Nat.le_of_not_gt
  intro he
  have hx := Nat.mul_le_mul_left t.length he
  change t.length * (2*vs.length+1) ≤ _ at hx
  have := h j hj
  omega

private def objects (M : List G) (j : G) (v : V) :=
  decide (0 < r v j) && M.all fun x => decide (r v x < r v j)

/-- An objection comes from either a rank above the target, or an unmet voter
    who also objects to the residual committee. -/
private theorem charge (M P : List G) (j : G) :
    (vs.filter (objects r (M++P) j)).length ≤
      (vs.filter (fun v => decide (d v < r v j))).length +
      ((vs.filter (unmet r d M)).filter (objects r P j)).length := by
  rw [List.filter_filter,← Sfilter,← Sfilter,← Sfilter,← Sadd]
  apply Smono
  intro v _
  split
  next ho =>
    simp only [objects,List.all_append,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ho
    by_cases h : d v < r v j
    · simp [h]
    have hu : unmet r d M v = true := by
      simp only [unmet,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨Nat.lt_of_lt_of_le ho.1 (Nat.le_of_not_gt h),
        fun x hx => Nat.lt_of_lt_of_le (ho.2.1 x hx) (Nat.le_of_not_gt h)⟩
    have hp : objects r P j v = true := by
      simp only [objects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨ho.1,ho.2.2⟩
    simp [hp,hu,h]
  next => exact Nat.zero_le _

/-- A constant-factor committee exists for every finite profile.
    The budget counts entries, so it also bounds the number of distinct goods. -/
theorem exists_committee_40 (vs : List V) (gs : List G) (rank : V → G → Nat) (k : Nat) :
    ∃ M : List G, (∀ j ∈ M, j ∈ gs) ∧ M.length ≤ k ∧
      ∀ j ∈ gs, (k+1) * (vs.filter (fun v => decide (0 < rank v j) &&
        M.all (fun x => decide (rank v x < rank v j)))).length ≤ 40 * vs.length := by
  induction k using Nat.strongRecOn generalizing vs with
  | ind k ih =>
    by_cases hk : k < 40
    · exact ⟨[], by simp, by simp, fun _ _ =>
        Nat.mul_le_mul (by omega) (List.length_filter_le _ _)⟩
    obtain ⟨M,d,hM,hl,hfrac,hret⟩ := stage vs gs rank (k/8) (by omega)
    let u := vs.filter (unmet rank d M)
    obtain ⟨P,hP,hp,hrec⟩ := ih (k/2) (by omega) u
    refine ⟨M++P, fun x hx => (List.mem_append.mp hx).elim (hM x) (hP x),
      by rw [List.length_append]; omega, ?_⟩
    intro j hj
    apply Nat.le_trans (Nat.mul_le_mul_left _ (charge vs rank d M P j))
    rw [Nat.mul_add]
    have h1 := Nat.mul_le_mul_right (vs.filter fun v => decide (d v < rank v j)).length
      (show k+1 ≤ 10*(k/8) by omega)
    have h2 := Nat.mul_le_mul_right (u.filter (objects rank P j)).length
      (show k+1 ≤ 2*(k/2+1) by omega)
    have h3 := hret j hj
    have h4 : (k/2+1) * (u.filter (objects rank P j)).length ≤ 40 * u.length := hrec j hj
    rw [Nat.mul_assoc 10] at h1
    rw [Nat.mul_assoc 2] at h2
    unfold u at h2 h4
    omega

/-- The interface used by the menu construction. -/
theorem exists_committee (vs : List V) (gs : List G) (rank : V → G → Nat) (k : Nat) :
    ∃ M : List G, (∀ j ∈ M, j ∈ gs) ∧ M.length ≤ k ∧
      ∀ j ∈ gs, (k+1) * (vs.filter (fun v => decide (0 < rank v j) &&
        M.all (fun x => decide (rank v x < rank v j)))).length ≤ 128 * vs.length := by
  obtain ⟨M, hM, hl, hb⟩ := exists_committee_40 vs gs rank k
  exact ⟨M, hM, hl, fun j hj => Nat.le_trans (hb j hj) (by omega)⟩

end Walras.Committee
#print axioms Walras.Committee.exists_committee_40
#print axioms Walras.Committee.exists_committee
