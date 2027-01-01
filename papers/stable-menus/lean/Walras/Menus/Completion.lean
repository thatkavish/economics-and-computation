module
public import Walras.Menus.Lower

@[expose] public section

/-! Padding with new goods and completing every ballot, including
a theorem allowing *arbitrary* strict completions below the listed ranks. -/
namespace Walras.Menus.Lower
variable {G V : Type} {P : List V} {U : List G} {T u : Nat}
    {r w : V → G → Nat}

/-- Every formerly acceptable good has exactly its former set of
inferiors, and stays acceptable. -/
def ExtendsRanks (r w : V → G → Nat) : Prop :=
  ∀ v x, 0 < r v x → 0 < w v x ∧
    ∀ y, w v y < w v x ↔ r v y < r v x

theorem tally_le {f g : V → Prop} (h : ∀ v ∈ P, f v → g v) :
    tally P f ≤ tally P g := by
  classical
  induction P with
  | nil => simp [tally]
  | cons v vs ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    have hv := h v (by simp)
    simp only [tally,List.countP_cons,decide_eq_true_eq] at tail ⊢
    split <;> split <;> grind

theorem preserve_low (ext : ExtendsRanks r w) {S : G → Prop} (cov : CoversAll r P S)
    (x : G) : tally P (Test w S x) ≤ tally P (Test r S x) := by
  apply tally_le
  intro v hv test
  have hp : 0 < r v x := by
    by_cases h : r v x = 0
    · exfalso
      apply cov v hv
      intro y hy
      by_cases hp : 0 < r v y
      · have better := ((ext v y hp).2 x).mpr (by omega)
        have ne : y ≠ x := by intro eq; subst y; omega
        have := test.2 y hy ne
        omega
      · omega
    · omega
  exact ⟨hp, fun y hy ne => ((ext v x hp).2 y).mp (test.2 y hy ne)⟩

theorem preserve_high (ext : ExtendsRanks r w) (S : G → Prop) (x : G) :
    tally P (Test r S x) ≤ tally P (Test w S x) := by
  apply tally_le
  intro v _ test
  have h := ext v x test.1
  exact ⟨h.1, fun y hy ne => (h.2 y).mpr (test.2 y hy ne)⟩

/-- Every extension below the old listed goods is still an obstruction.
The classification into covering and noncovering uses the original lists. -/
theorem no_solution_extended [DecidableEq G] (ob : Obstruction r P U T u)
    (ext : ExtendsRanks r w) (h : Nat) {t' u' : Nat} (ht : h*T < t') (hu : u' ≤ h*u) :
    ¬∃ M : List G, M.Nodup ∧ M ⊆ U ∧
      (∀ x ∈ M, t' ≤ PublicGoods.demand w (mulVoters P h) (M.erase x) x) ∧
      ∀ j ∈ U, j ∉ M → PublicGoods.demand w (mulVoters P h) M j < u' := by
  rintro ⟨M,hn,_,viable,quiet⟩
  by_cases cov : CoversAll r P (fun y => y ∈ M)
  · obtain ⟨x, _, hx, low⟩ := ob.dense _ cov
    have hv := viable x hx
    rw [test_of_offer _ hn, tally_mul] at hv
    have hle := Nat.le_trans (preserve_low ext cov x) low
    exact Nat.not_le.mpr ht (Nat.le_trans hv (Nat.mul_le_mul_left _ hle))
  · obtain ⟨x, sub, hx, high⟩ := ob.sparse _ cov
    have hq := quiet x sub hx
    rw [test_of_absent _ hx, tally_mul] at hq
    have hge := Nat.le_trans high (preserve_high ext _ x)
    exact Nat.not_le.mpr hq (Nat.le_trans hu (Nat.mul_le_mul_left _ hge))

def padGoods (U : List G) (b : Nat) : List (G ⊕ Fin b) :=
  U.map Sum.inl ++ (List.finRange b).map Sum.inr

def padRank (r : V → G → Nat) (b : Nat) (v : V) : G ⊕ Fin b → Nat
  | .inl x => r v x
  | .inr _ => 0

theorem pad_nodup (hu : U.Nodup) (b : Nat) : (padGoods U b).Nodup := by
  have left : (U.map (Sum.inl (β:=Fin b))).Nodup := by
    simpa [List.Nodup,List.pairwise_map] using hu
  have right : ((List.finRange b).map (Sum.inr (α:=G))).Nodup := by
    simpa [List.Nodup,List.pairwise_map] using List.nodup_finRange b
  simp only [padGoods,List.nodup_append,left,right]
  simp [List.mem_map] <;> grind

theorem pad_full (full : ∀ x, x ∈ U) (b : Nat) (x : G ⊕ Fin b) : x ∈ padGoods U b := by
  cases x <;> simp [padGoods,full,List.mem_finRange]

theorem pad_strict (hs : strict r) (b : Nat) : strict (padRank r b) := by
  intro v x y hp he
  cases x <;> cases y <;> simp [padRank] at * <;> first | exact hs _ _ _ hp he | omega

theorem pad_ob (ob : Obstruction r P U T u) (b : Nat) (full : ∀ x, x ∈ U) :
    Obstruction (padRank r b) P (padGoods U b) T u := by
  have cov (S : G ⊕ Fin b → Prop) :
      CoversAll (padRank r b) P S ↔ CoversAll r P (fun x => S (.inl x)) := by
    have eq (v : V) : Miss (padRank r b) S v ↔ Miss r (fun x => S (.inl x)) v := by
      constructor
      · exact fun h x hx => h (.inl x) hx
      · intro h x hx
        cases x with
        | inl x => exact h x hx
        | inr x => rfl
    simp only [CoversAll,eq]
  have testing (S : G ⊕ Fin b → Prop) (x : G) :
      tally P (Test (padRank r b) S (.inl x)) =
        tally P (Test r (fun x => S (.inl x)) x) := by
    apply tally_congr
    intro v _
    constructor
    · rintro ⟨hp,ht⟩
      exact ⟨hp,fun y hy ne => ht (.inl y) hy (by simp [ne])⟩
    · rintro ⟨hp,ht⟩
      refine ⟨hp,?_⟩
      intro y hy ne
      cases y with
      | inl y => exact ht y hy (by simpa using ne)
      | inr y => exact hp
  constructor
  · intro S hc
    obtain ⟨x,_,on,le⟩ := ob.dense _ ((cov S).mp hc)
    exact ⟨.inl x,pad_full full b _,on,by rwa [testing]⟩
  · intro S hc
    obtain ⟨x,_,off,ge⟩ := ob.sparse _ (fun h => hc ((cov S).mpr h))
    exact ⟨.inl x,pad_full full b _,off,by rwa [testing]⟩

section Fill
variable [DecidableEq G]

def fillRanks (U : List G) (r : V → G → Nat) (v : V) (x : G) : Nat :=
  if r v x = 0 then U.idxOf x + 1 else U.length + r v x

theorem fill_pos (v : V) (x : G) : 0 < fillRanks U r v x := by
  unfold fillRanks
  split <;> omega

theorem fill_extends (full : ∀ x, x ∈ U) : ExtendsRanks r (fillRanks U r) := by
  intro v x hp
  refine ⟨fill_pos _ _,?_⟩
  intro y
  have := List.idxOf_lt_length_of_mem (full y)
  unfold fillRanks
  split <;> split <;> omega

theorem fill_strict (full : ∀ x, x ∈ U) (hs : strict r) : strict (fillRanks U r) := by
  intro v x y _ he
  have hx := List.idxOf_lt_length_of_mem (full x)
  have hy := List.idxOf_lt_length_of_mem (full y)
  unfold fillRanks at he
  split at he <;> split at he
  · have eq : U.idxOf x = U.idxOf y := by omega
    have ev : U[U.idxOf x] = U[U.idxOf y] := by simp [eq]
    rwa [List.getElem_idxOf hx,List.getElem_idxOf hy] at ev
  · omega
  · omega
  · exact hs v x y (by omega) (by omega)

end Fill

/-- Complete strict preferences on any larger universe, with explicit numbers
of voters and all integer replications. -/
theorem complete_lower (n h g t' u' : Nat) (hg : 3^n ≤ g)
    (ht : h*cut n < t') (hu : u' ≤ h*attack n) :
    ∃ (X Y : Type) (W : List X) (A : List Y) (v : X → Y → Nat),
      W.length = h*mass n ∧ A.length = g ∧ A.Nodup ∧ (∀ y, y ∈ A) ∧
      strict v ∧ (∀ x y, 0 < v x y) ∧
      ∀ [DecidableEq Y], ¬∃ M : List Y, M.Nodup ∧ M ⊆ A ∧
        (∀ x ∈ M, t' ≤ PublicGoods.demand v W (M.erase x) x) ∧
        ∀ j ∈ A, j ∉ M → PublicGoods.demand v W M j < u' := by
  classical
  obtain ⟨X,Y,W,A,v,hw,ha,hn,full,hs,_,ob⟩ := build n
  let b := g-3^n
  let U' := padGoods A b
  let r' := padRank v b
  let w' := fillRanks U' r'
  have all' := pad_full full b
  have ext : ExtendsRanks r' w' := fill_extends all'
  refine ⟨X,Y ⊕ Fin b,mulVoters W h,U',w',?_,?_,pad_nodup hn b,all',
    fill_strict all' (pad_strict hs b),fill_pos,?_⟩
  · rw [mul_length, hw]
  · simp [U',padGoods,ha,b,Nat.add_sub_cancel' hg]
  · intro inst
    exact no_solution_extended (pad_ob ob b full) ext h ht hu

end Walras.Menus.Lower
