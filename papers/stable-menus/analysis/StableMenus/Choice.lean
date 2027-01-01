module
public import StableMenus.Model

@[expose] public section
/-! Relate the score-based tests in the two proofs to the choice rule in §1.
A voter selects a highest-ranked acceptable offer, or abstains if there is none. -/
namespace Walras.Menus.Analysis
open PublicGoods
variable {V G : Type}

/-- Encode ordered lists, best first. A missing good has score zero. -/
def score [DecidableEq G] (ballots : V → List G) (v : V) (x : G) : ℕ :=
  (ballots v).length - (ballots v).idxOf x

theorem score_positive [DecidableEq G] (b : V → List G) (v : V) (x : G) :
    0 < score b v x ↔ x ∈ b v := by
  rw [score, ← List.idxOf_lt_length_iff]
  omega

theorem score_order [DecidableEq G] (b : V → List G) (v : V) (x y : G) :
    score b v y < score b v x ↔ (b v).idxOf x < (b v).idxOf y := by
  have := List.idxOf_le_length (a := y) (l := b v)
  unfold score
  omega

theorem score_strict [DecidableEq G] (b : V → List G) : Lower.strict (score b) := by
  intro v x y hx e
  unfold score at hx e
  have h₁ : (b v).idxOf x < (b v).length := by omega
  have h₂ : (b v).idxOf y < (b v).length := by omega
  have same : (b v).idxOf x = (b v).idxOf y := by omega
  have he : (b v)[(b v).idxOf x] = (b v)[(b v).idxOf y] := by simp [same]
  rwa [List.getElem_idxOf h₁, List.getElem_idxOf h₂] at he

/-- Ordinary utility maximization over available goods with a positive outside-option test. -/
def Chooses (r : V → G → ℕ) (v : V) (M : List G) (x : G) : Prop :=
  x ∈ M ∧ 0 < r v x ∧ ∀ y ∈ M, r v y ≤ r v x

theorem unique_or_abstain {r : V → G → ℕ} (hs : Lower.strict r) (v : V) (M : List G) :
    (∀ x ∈ M, r v x = 0) ∨ ∃! x, Chooses r v M x := by
  classical
  by_cases h : ∀ x ∈ M, r v x = 0
  · exact .inl h
  push Not at h
  obtain ⟨x,hx,hp⟩ := h
  obtain ⟨z,hz,max⟩ := M.toFinset.exists_max_image (r v) ⟨x,List.mem_toFinset.mpr hx⟩
  simp only [List.mem_toFinset] at hz max
  have pos := lt_of_lt_of_le (Nat.pos_of_ne_zero hp) (max x hx)
  exact .inr ⟨z, ⟨hz,pos,max⟩, fun y h => hs v y z h.2.1
    (le_antisymm (max y h.1) (h.2.2 _ hz))⟩

/-- User counts from first principles. The filter counts each ballot occurrence. -/
noncomputable def users (r : V → G → ℕ) (P : List V) (M : List G) (x : G) : ℕ := by
  classical
  exact (P.filter (fun v => decide (Chooses r v M x))).length

theorem current_users [DecidableEq G] {r : V → G → ℕ} (hs : Lower.strict r)
    (P : List V) {M : List G} (nd : M.Nodup) {x : G} (hx : x ∈ M) :
    demand r P (M.erase x) x = users r P M x := by
  classical
  unfold demand users
  congr 1
  apply List.filter_congr
  intro v _
  rw [Bool.eq_iff_iff]
  rw [decide_eq_true_eq]
  simp only [PublicGoods.wants, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Chooses, nd.mem_erase_iff]
  constructor
  · rintro ⟨hp,top⟩
    refine ⟨hx,hp,fun y hy => ?_⟩
    by_cases h : y = x
    · exact le_of_eq (congrArg _ h)
    · exact (top y ⟨h,hy⟩).le
  · rintro ⟨_,hp,top⟩
    exact ⟨hp, fun y hy => lt_of_le_of_ne (top y hy.2)
      (fun e => hy.1 (hs v x y hp e.symm).symm)⟩

theorem new_users [DecidableEq G] {r : V → G → ℕ} (hs : Lower.strict r)
    (P : List V) {M : List G} (nd : M.Nodup) {x : G} (hx : x ∉ M) :
    demand r P M x = users r P (x :: M) x := by
  simpa using current_users hs P (List.nodup_cons.mpr ⟨hx,nd⟩) List.mem_cons_self

/-- Equivalence between the predicate used in the proofs and the economic test
that directly counts choices before and after each possible entry. -/
theorem stable_iff_choices [DecidableEq G] {r : V → G → ℕ} (hs : Lower.strict r)
    (P : List V) (U M : List G) (t u : ℕ) :
    Stable P U r t u M ↔ M.Nodup ∧ M ⊆ U ∧
      (∀ x ∈ M, t ≤ users r P M x) ∧
      (∀ j ∈ U, j ∉ M → users r P (j :: M) j < u) := by
  constructor
  · rintro ⟨nd,sub,use,entry⟩
    exact ⟨nd,sub,fun x hx => (current_users hs P nd hx) ▸ use x hx,
      fun j hj absent => (new_users hs P nd absent) ▸ entry j hj absent⟩
  · rintro ⟨nd,sub,use,entry⟩
    exact ⟨nd,sub,fun x hx => (current_users hs P nd hx).symm ▸ use x hx,
      fun j hj absent => (new_users hs P nd absent).symm ▸ entry j hj absent⟩

end Walras.Menus.Analysis
