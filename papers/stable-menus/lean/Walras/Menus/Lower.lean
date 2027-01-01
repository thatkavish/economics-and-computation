module
public import Walras.Statement

@[expose] public section

/-!
Three-copy obstruction for stable menus. Values zero are unacceptable.
A test for x compares x with every offered good other than x, giving
the load for a member and a complaint for a nonmember.
-/
namespace Walras.Menus.Lower

variable {G V A B : Type}

inductive Color where
  | red
  | green
  | blue
  deriving DecidableEq, Repr

open Color

def nextC : Color → Color
  | red => green
  | green => blue
  | blue => red

def prevC : Color → Color
  | red => blue
  | green => red
  | blue => green

theorem next_ne (i : Color) : nextC i ≠ i := by cases i <;> decide

theorem ne_prev (i : Color) : i ≠ prevC i := by cases i <;> decide

theorem prev_next (i : Color) : prevC (nextC i) = i := by cases i <;> rfl

theorem next_prev (i : Color) : nextC (prevC i) = i := by cases i <;> rfl

def three (f : Color → List A) := f red ++ f green ++ f blue

theorem mem_three {x : A} {f : Color → List A} :
    x ∈ three f ↔ ∃ i, x ∈ f i := by
  simp only [three, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨red,h⟩
    · exact ⟨green,h⟩
    · exact ⟨blue,h⟩
  · rintro ⟨i,h⟩
    cases i <;> simp [h]

def copies (U : List G) : List (Color × G) :=
  three (fun c => U.map (fun x => (c,x)))

def pair (P : List V) (c : Color) : List (Color × V × V) :=
  P.flatMap (fun a => P.map (fun b => (c,a,b)))

def pairs (P : List V) : List (Color × V × V) := three (pair P)

theorem mem_copies {i : Color} {x : G} {U : List G} :
    (i,x) ∈ copies U ↔ x ∈ U := by
  simp [copies,mem_three]

theorem mem_pairs {i : Color} {a b : V} {P : List V} :
    (i,a,b) ∈ pairs P ↔ a ∈ P ∧ b ∈ P := by
  simp [pairs,mem_three,pair]
  exact ⟨by rintro ⟨_,_,ha,_,hb,rfl,rfl,rfl⟩; exact ⟨ha,hb⟩,
    fun h => ⟨i,a,h.1,b,h.2,rfl,rfl,rfl⟩⟩

theorem length_copies (U : List G) : (copies U).length = 3*U.length := by
  simp [copies,three]
  omega

theorem length_pair (P : List V) (i : Color) :
    (pair P i).length = P.length * P.length := by
  have h (Q : List V) :
      (Q.flatMap (fun a => P.map (fun b => (i,a,b)))).length = Q.length * P.length := by
    induction Q with
    | nil => simp
    | cons a Q ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons, Nat.add_mul, ih]
      omega
  exact h P

theorem length_pairs (P : List V) : (pairs P).length = 3 * P.length * P.length := by
  simp only [pairs,three,List.length_append,length_pair]
  rw [Nat.mul_assoc]
  omega

def strict (r : V → G → Nat) : Prop :=
  ∀ v x y, 0 < r v x → r v x = r v y → x = y

def Dom (r : V → G → Nat) (k : Nat) : Prop := ∀ v x, r v x ≤ k

def Miss (r : V → G → Nat) (S : G → Prop) (v : V) : Prop :=
  ∀ y, S y → r v y = 0

def Test (r : V → G → Nat) (S : G → Prop) (x : G) (v : V) : Prop :=
  0 < r v x ∧ ∀ y, S y → y ≠ x → r v y < r v x

noncomputable def tally (P : List A) (f : A → Prop) : Nat :=
  by classical exact P.countP (fun v => decide (f v))

theorem tally_congr {P : List A} {f g : A → Prop}
    (h : ∀ v ∈ P, f v ↔ g v) : tally P f = tally P g := by
  classical
  apply List.countP_congr
  simp only [decide_eq_true_eq]
  exact h

theorem tally_add (P Q : List A) (f : A → Prop) :
    tally (P++Q) f = tally P f + tally Q f := by
  classical
  exact List.countP_append

theorem tally_pos {P : List A} {f : A → Prop} :
    0 < tally P f ↔ ∃ v ∈ P, f v := by
  classical
  simp [tally, List.countP_pos_iff]

theorem tally_true (P : List A) : tally P (fun _ => True) = P.length := by
  classical
  simp [tally]

theorem tally_empty {P : List A} {f : A → Prop}
    (h : ∀ v ∈ P, ¬f v) : tally P f = 0 := by
  classical
  exact List.countP_eq_zero.mpr (by simpa using h)

theorem tally_cross (P : List A) (Q : List B) (f : A → Prop) (g : B → Prop)
    (F : A → B → V) (h : V → Prop)
    (hn : ∀ a b, h (F a b) ↔ f a ∧ g b) :
    tally (P.flatMap (fun a => Q.map (F a))) h = tally P f * tally Q g := by
  classical
  have row (a : A) :
      tally (Q.map (F a)) h = if f a then tally Q g else 0 := by
    induction Q with
    | nil => simp [tally]
    | cons b Q ih =>
      simp only [tally, List.map_cons, List.countP_cons, decide_eq_true_eq, hn] at ih ⊢
      by_cases ha : f a <;> simp [ha] at *
      all_goals omega
  induction P with
  | nil => simp [tally]
  | cons a P ih =>
    rw [List.flatMap_cons,tally_add,row,ih]
    have inc : tally (a::P) f = tally P f + if f a then 1 else 0 := by
      simp [tally, List.countP_cons]
    rw [inc,Nat.add_mul]
    split <;> simp [Nat.add_comm]

/-- The new voter reads the first copy's ranking before the next one's. -/
def liftRank (r : V → G → Nat) (k : Nat) (v : Color × V × V)
    (x : Color × G) : Nat :=
  if x.1 = v.1 then
    if r v.2.1 x.2 = 0 then 0 else k + r v.2.1 x.2
  else if x.1 = nextC v.1 then r v.2.2 x.2 else 0

def sectionAt (S : Color × G → Prop) (i : Color) (x : G) := S (i,x)

variable {r : V → G → Nat} {k : Nat} (S : Color × G → Prop) (P : List V)

theorem first (r : V → G → Nat) (k : Nat) (i : Color) (a b : V) (x : G) :
    liftRank r k (i,a,b) (i,x) = if r a x = 0 then 0 else k+r a x := by
  simp [liftRank]

theorem second (r : V → G → Nat) (k : Nat) (i : Color) (a b : V) (x : G) :
    liftRank r k (i,a,b) (nextC i,x) = r b x := by
  simp [liftRank, next_ne]

theorem lift_bound (bound : Dom r k) : Dom (liftRank r k) (2*k) := by
  rintro ⟨i,a,b⟩ ⟨j,x⟩
  have h := bound a x
  have h' := bound b x
  unfold liftRank
  simp only
  split <;> split <;> omega

theorem lift_strict (bound : Dom r k) (s : strict r) : strict (liftRank r k) := by
  rintro ⟨i,a,b⟩ ⟨j,x⟩ ⟨l,y⟩ hp he
  have hb := bound b x
  have hc := bound b y
  have ha := s a x y
  have hd := s b x y
  simp only [liftRank, Prod.mk.injEq] at *
  split at hp <;> split at hp <;> grind

theorem miss_pair (i : Color) (a b : V) :
    Miss (liftRank r k) S (i,a,b) ↔
      Miss r (sectionAt S i) a ∧ Miss r (sectionAt S (nextC i)) b := by
  constructor
  · intro h
    constructor
    · intro x hx
      have hh := h (i,x) hx
      rw [first] at hh
      split at hh <;> omega
    · intro x hx
      have hh := h (nextC i,x) hx
      rwa [second] at hh
  · rintro ⟨ha,hb⟩ ⟨j,y⟩ hy
    by_cases h : j = i
    · subst j
      simp [first, ha y hy]
    by_cases h' : j = nextC i
    · subst j
      rw [second]
      exact hb y hy
    simp [liftRank, h, h']

theorem test_first (bound : Dom r k) (i : Color) (a b : V) (x : G) :
    Test (liftRank r k) S (i,x) (i,a,b) ↔ Test r (sectionAt S i) x a := by
  constructor
  · rintro ⟨hp,ht⟩
    rw [first] at hp
    have hx : 0 < r a x := by split at hp <;> omega
    refine ⟨hx,?_⟩
    intro y hy hne
    have hh := ht (i,y) hy (by simp [hne])
    rw [first,first] at hh
    split at hh <;> split at hh <;> omega
  · rintro ⟨hp,ht⟩
    have pos : liftRank r k (i,a,b) (i,x) = k + r a x := by
      rw [first]; split <;> omega
    refine ⟨by omega,?_⟩
    rintro ⟨j,y⟩ hy ne
    by_cases h : j = i
    · subst j
      have hb := ht y hy (by intro he; apply ne; rw [he])
      rw [first, pos]
      split <;> omega
    · have hb := bound b y
      rw [pos]
      simp only [liftRank, h, ↓reduceIte]
      split <;> omega

theorem test_second (bound : Dom r k) (i : Color) (a b : V) (x : G) :
    Test (liftRank r k) S (nextC i,x) (i,a,b) ↔
      Miss r (sectionAt S i) a ∧ Test r (sectionAt S (nextC i)) x b := by
  constructor
  · rintro ⟨hp,ht⟩
    rw [second] at hp
    refine ⟨?_,hp,?_⟩
    · intro y hy
      have hh := ht (i,y) hy (by simp [Ne.symm (next_ne i)])
      have hb := bound b x
      rw [first,second] at hh
      split at hh <;> omega
    · intro y hy hne
      have hh := ht (nextC i,y) hy (by simp [hne])
      rwa [second,second] at hh
  · rintro ⟨ha,hp,ht⟩
    refine ⟨by rwa [second],?_⟩
    rintro ⟨j,y⟩ hy ne
    rw [second]
    by_cases h : j = i
    · subst j
      simpa [first, ha y hy] using hp
    by_cases hn : j = nextC i
    · subst j
      rw [second]
      exact ht y hy (by intro he; apply ne; rw [he])
    simpa [liftRank,h,hn] using hp

theorem pair_demand (bound : Dom r k) (i : Color) (x : G) :
    tally (pairs P) (Test (liftRank r k) S (i,x)) =
      (P.length + tally P (Miss r (sectionAt S (prevC i)))) *
        tally P (Test r (sectionAt S i) x) := by
  let obj := Test (liftRank r k) S (i,x)
  let demand := tally P (Test r (sectionAt S i) x)
  have h1 : tally (pair P i) obj = demand * P.length := by
    unfold pair demand
    rw [← tally_true P]
    exact tally_cross P P _ _ (fun a b => (i,a,b)) obj
      (fun a b => (test_first S bound i a b x).trans (by simp))
  have h2 : tally (pair P (prevC i)) obj =
      tally P (Miss r (sectionAt S (prevC i))) * demand := by
    exact tally_cross P P _ _ (fun a b => (prevC i,a,b)) obj
      (fun a b => by simpa [next_prev] using test_second S bound (prevC i) a b x)
  have h3 : tally (pair P (nextC i)) obj = 0 := by
    apply tally_empty
    rintro ⟨c,a,b⟩ h hp
    have hc : c = nextC i := by
      simp [pair] at h
      grind
    subst c
    have h0 := hp.1
    have hn : i ≠ nextC (nextC i) := by cases i <;> decide
    simp [liftRank,Ne.symm (next_ne i),hn] at h0
  change tally (pairs P) obj = _ * demand
  rw [pairs, three, tally_add, tally_add, Nat.add_mul, Nat.mul_comm P.length]
  cases i <;> simp only [prevC,nextC] at * <;> omega

def CoversAll (r : V → G → Nat) (P : List V) (A : G → Prop) : Prop :=
  ∀ v ∈ P, ¬Miss r A v

theorem uncovered_iff {D : G → Prop} :
    ¬CoversAll r P D ↔ ∃ v ∈ P, Miss r D v := by
  classical
  simp [CoversAll, Classical.not_forall]

theorem uncovered_pair :
    ¬CoversAll (liftRank r k) (pairs P) S ↔
      ∃ i, ¬CoversAll r P (sectionAt S (prevC i)) ∧ ¬CoversAll r P (sectionAt S i) := by
  simp only [uncovered_iff]
  constructor
  · rintro ⟨⟨j,a,b⟩, hp, hm⟩
    obtain ⟨aP,bP⟩ := mem_pairs.mp hp
    obtain ⟨ma,mb⟩ := (miss_pair S j a b).mp hm
    exact ⟨nextC j,⟨a,aP,by rwa [prev_next]⟩,b,bP,mb⟩
  · rintro ⟨i,⟨a,aP,ma⟩,⟨b,bP,mb⟩⟩
    refine ⟨(prevC i,a,b), mem_pairs.mpr ⟨aP,bP⟩,?_⟩
    rw [miss_pair, next_prev]
    exact ⟨ma,mb⟩

theorem color_dichotomy (p : Color → Prop)
    (h : ¬∃ i, ¬p (prevC i) ∧ ¬p i) :
    ∃ i, p (prevC i) ∧ p i := by
  have h1 : ¬(¬p blue ∧ ¬p red) := fun a => h ⟨red,a⟩
  have h2 : ¬(¬p red ∧ ¬p green) := fun a => h ⟨green,a⟩
  have h3 : ¬(¬p green ∧ ¬p blue) := fun a => h ⟨blue,a⟩
  by_cases a : p blue ∧ p red
  · exact ⟨red,a⟩
  by_cases b : p red ∧ p green
  · exact ⟨green,b⟩
  exact ⟨blue,by change p green ∧ p blue; grind⟩

/-- The invariant separates menus according to coverage, not their size. -/
structure Obstruction (r : V → G → Nat) (P : List V) (U : List G) (T u : Nat) : Prop where
  dense : ∀ S : G → Prop, CoversAll r P S →
    ∃ x ∈ U, S x ∧ tally P (Test r S x) ≤ T
  sparse : ∀ S : G → Prop, ¬CoversAll r P S →
    ∃ x ∈ U, ¬S x ∧ u ≤ tally P (Test r S x)

variable {U : List G} {T u : Nat}

theorem replicate_step (bound : Dom r k) (h : Obstruction r P U T u) :
    Obstruction (liftRank r k) (pairs P) (copies U) (P.length*T) ((P.length+1)*u) := by
  constructor
  · intro D cover
    have hh : ¬∃ i, ¬CoversAll r P (sectionAt D (prevC i)) ∧
        ¬CoversAll r P (sectionAt D i) :=
      fun hn => ((uncovered_pair (r:=r) (k:=k) D P).mpr hn) cover
    obtain ⟨i, hp, hi⟩ := color_dichotomy (fun j => CoversAll r P (sectionAt D j)) hh
    obtain ⟨x, hx, hD, small⟩ := h.dense _ hi
    refine ⟨(i,x),mem_copies.mpr hx,hD,?_⟩
    rw [pair_demand D P bound, tally_empty hp, Nat.add_zero]
    exact Nat.mul_le_mul_left _ small
  · intro D sparse
    obtain ⟨i,hp,hi⟩ := (uncovered_pair D P).mp sparse
    obtain ⟨x, hx, hD, large⟩ := h.sparse _ hi
    refine ⟨(i,x),mem_copies.mpr hx,hD,?_⟩
    rw [pair_demand D P bound]
    have pos := tally_pos.mpr ((uncovered_iff P).mp hp)
    exact Nat.mul_le_mul (by omega) large

theorem copies_nodup (hu : U.Nodup) : (copies U).Nodup := by
  have one (i : Color) : (U.map (fun x => (i,x))).Nodup := by
    simpa [List.Nodup,List.pairwise_map] using hu
  simp only [copies,three,List.nodup_append,one]
  simp [List.mem_map] <;> grind

def mulVoters (P : List V) (h : Nat) : List V :=
  P.flatMap (fun a => List.replicate h a)

theorem mul_length (h : Nat) : (mulVoters P h).length = h*P.length := by
  induction P with
  | nil => simp [mulVoters]
  | cons v vs ih =>
    simp only [mulVoters,List.flatMap_cons,List.length_append,List.length_replicate,
      List.length_cons, Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

theorem tally_mul (f : V → Prop) (h : Nat) :
    tally (mulVoters P h) f = h*tally P f := by
  classical
  induction P with
  | nil => simp [tally,mulVoters]
  | cons v vs ih =>
    simp only [tally,mulVoters,List.flatMap_cons,List.countP_append,List.countP_cons,
      List.countP_replicate, Nat.mul_add] at ih ⊢
    rw [ih]
    split <;> simp [Nat.add_comm]

theorem test_of_offer [DecidableEq G] {M : List G} (hn : M.Nodup) (x : G) :
    PublicGoods.demand r P (M.erase x) x = tally P (Test r (fun y => y ∈ M) x) := by
  classical
  unfold PublicGoods.demand tally
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro v _
  simp only [PublicGoods.wants, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq,
    hn.mem_erase_iff, Test]
  grind

theorem test_of_absent {M : List G} {x : G} (hx : x ∉ M) :
    PublicGoods.demand r P M x = tally P (Test r (fun y => y ∈ M) x) := by
  classical
  unfold PublicGoods.demand tally
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro v _
  simp only [PublicGoods.wants, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq,Test]
  grind

theorem no_solution [DecidableEq G] (ob : Obstruction r P U T u) (h : Nat)
    {t' u' : Nat} (ht : h*T < t') (hu : u' ≤ h*u) :
    ¬∃ M : List G, M.Nodup ∧ M ⊆ U ∧
      (∀ x ∈ M, t' ≤ PublicGoods.demand r (mulVoters P h) (M.erase x) x) ∧
      ∀ j ∈ U, j ∉ M → PublicGoods.demand r (mulVoters P h) M j < u' := by
  rintro ⟨M,hn,_,viable,quiet⟩
  by_cases cov : CoversAll r P (fun y => y ∈ M)
  · obtain ⟨x, _, hx, low⟩ := ob.dense _ cov
    have hv := viable x hx
    rw [test_of_offer _ hn, tally_mul] at hv
    exact Nat.not_le.mpr ht (Nat.le_trans hv (Nat.mul_le_mul_left _ low))
  · obtain ⟨x, sub, hx, high⟩ := ob.sparse _ cov
    have hq := quiet x sub hx
    rw [test_of_absent _ hx, tally_mul] at hq
    exact Nat.not_le.mpr hq (Nat.le_trans hu (Nat.mul_le_mul_left _ high))

def mass : Nat → Nat
  | 0 => 1
  | n+1 => 3 * mass n * mass n

def cut : Nat → Nat
  | 0 => 1
  | n+1 => mass n * cut n

def attack : Nat → Nat
  | 0 => 1
  | n+1 => (mass n + 1) * attack n

theorem base_obstruction :
    Obstruction (fun (_ : Unit) (_ : Unit) => 1) [()] [()] 1 1 := by
  classical
  constructor
  · intro D cover
    have on : D () := by
      apply Classical.byContradiction
      intro h
      apply cover () (by simp)
      intro y hy
      exact False.elim (h hy)
    exact ⟨(),by simp,on,by exact List.countP_le_length⟩
  · intro D sparse
    have off : ¬D () := by
      intro h
      apply sparse
      intro v _ hv
      exact Nat.one_ne_zero (hv () h)
    refine ⟨(),by simp,off,?_⟩
    apply tally_pos.mpr
    exact ⟨(),by simp,by simp [Test]⟩

/-- The obstruction is an actual finite strict score profile. All goods of
the type are represented exactly once. Repetition of voter IDs is allowed. -/
theorem build (n : Nat) :
    ∃ (X Y : Type) (W : List X) (A : List Y) (v : X → Y → Nat),
      W.length = mass n ∧ A.length = 3^n ∧ A.Nodup ∧ (∀ y, y ∈ A) ∧
      strict v ∧ Dom v (2^n) ∧ Obstruction v W A (cut n) (attack n) := by
  induction n with
  | zero =>
    refine ⟨Unit,Unit,[()],[()],fun _ _ => 1, rfl, rfl, by simp, by simp, ?_, ?_, base_obstruction⟩
    · intro a x y _ _; cases x; cases y; rfl
    · intro _ _; simp
  | succ n ih =>
    obtain ⟨X,Y,W,A,v,hw,ha,hn,full,hs,hb,ob⟩ := ih
    refine ⟨_,_,pairs W,copies A,liftRank v (2^n),?_,?_,copies_nodup hn,?_,
      lift_strict hb hs,?_,?_⟩
    · rw [length_pairs, hw, mass]
    · rw [length_copies, ha, Nat.pow_succ, Nat.mul_comm]
    · rintro ⟨i,y⟩; exact mem_copies.mpr (full y)
    · rw [Nat.pow_succ,Nat.mul_comm]
      exact lift_bound hb
    · rw [cut, attack, ← hw]
      exact replicate_step W hb ob

/-- At every recursion depth and integer scale the usual menu inequalities
are jointly impossible. The model and ranking use the common Statement file. -/
theorem recursive_lower (n h t' u' : Nat) (ht : h*cut n < t') (hu : u' ≤ h*attack n) :
    ∃ (X Y : Type) (W : List X) (A : List Y) (v : X → Y → Nat),
      W.length = h*mass n ∧ A.length = 3^n ∧ A.Nodup ∧ (∀ y, y ∈ A) ∧
      strict v ∧ Dom v (2^n) ∧
      ∀ [DecidableEq Y], ¬∃ M : List Y, M.Nodup ∧ M ⊆ A ∧
        (∀ x ∈ M, t' ≤ PublicGoods.demand v W (M.erase x) x) ∧
        ∀ j ∈ A, j ∉ M → PublicGoods.demand v W M j < u' := by
  obtain ⟨X,Y,W,A,v,hw,ha,hn,full,hs,hb,ob⟩ := build n
  refine ⟨X,Y,mulVoters W h,A,v,?_,ha,hn,full,hs,hb,?_⟩
  · rw [mul_length, hw]
  · intro inst
    exact no_solution W ob h ht hu

/-- A counterexample strictly beyond the 8/3 limiting obstruction even
without replication. -/
theorem twenty_seven :
    ∃ (X Y : Type) (W : List X) (A : List Y) (v : X → Y → Nat),
      W.length = 2187 ∧ A.length = 27 ∧ A.Nodup ∧ (∀ y, y ∈ A) ∧
      strict v ∧ Dom v 8 ∧
      ∀ [DecidableEq Y], ¬∃ M : List Y, M.Nodup ∧ M ⊆ A ∧
        (∀ x ∈ M, 82 ≤ PublicGoods.demand v W (M.erase x) x) ∧
        ∀ j ∈ A, j ∉ M → PublicGoods.demand v W M j < 224 :=
  recursive_lower 3 1 82 224 (by decide) (by decide)

end Walras.Menus.Lower
