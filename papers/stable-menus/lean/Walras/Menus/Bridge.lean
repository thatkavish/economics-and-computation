module
public import Walras.Menus
public import Walras.Repair

@[expose] public section

/-!
Turn block counts into the common stable-menu formulation. The bridge only
uses the committee inequality, not a schedule or a menu-existence theorem.
-/
namespace Walras.Menus
variable {G V : Type} {s : V → G → Nat} {P : List V} {U M : List G}
  {p : Plan} {H B C T : Nat}

theorem best_lt_iff {s : G → Nat} {a : Nat} :
    best s M < a ↔ 0 < a ∧ ∀ y ∈ M, s y < a := by
  induction M with
  | nil => simp [best]
  | cons x xs ih =>
    rw [best, Nat.max_lt, ih]
    simp only [List.forall_mem_cons]
    grind

theorem same_count (s : V → G → Nat) (P : List V) (M : List G) (j : G) :
    complaints s P M j = PublicGoods.demand s P M j := by
  unfold complaints PublicGoods.demand
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro v _
  exact (decide_eq_true_iff.trans best_lt_iff).trans PublicGoods.wants_iff.symm

theorem simple_list (M : List G) :
    ∃ N : List G, N.Nodup ∧ ∀ y, y ∈ N ↔ y ∈ M := by
  classical
  induction M with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨N, hn, eq⟩ := ih
    by_cases h : x ∈ N
    · refine ⟨N, hn, ?_⟩
      intro y
      rw [List.mem_cons, ← eq]
      grind
    · exact ⟨x :: N, List.nodup_cons.mpr ⟨h,hn⟩, by simp [eq]⟩

private theorem count_le {f g : V → Bool} (h : ∀ v, f v = true → g v = true) :
    P.countP f ≤ P.countP g := by
  induction P with
  | nil => simp
  | cons v vs ih =>
    simp only [List.countP_cons]
    have hv := h v
    split <;> split <;> grind

theorem convert [DecidableEq G] (st : Stable s P U T B M) :
    ∃ N, PublicGoods.stable s P U N T B := by
  obtain ⟨N, hn, eq⟩ := simple_list M
  refine ⟨N, hn, fun {j} hj => st.1 j ((eq j).mp hj), ?_, ?_⟩
  · intro x hx
    apply Nat.lt_of_lt_of_le (st.2.1 x ((eq x).mp hx))
    unfold users PublicGoods.demand
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply count_le
    intro v hv
    have h := user_iff.mp hv
    refine PublicGoods.wants_iff.mpr ⟨h.1.2.1, ?_⟩
    intro y hy
    have hm := hn.mem_erase_iff.mp hy
    exact h.2 y ((eq y).mp hm.2) hm.1
  · intro j hj
    rw [← same_count]
    exact Nat.le_trans (complaints_mono (fun y hy => (eq y).mpr hy)) (st.2.2 j hj)

/-- A purely numerical sufficient condition for each booked committee.
A = C*T is the product of the committee constant and the deletion threshold. -/
def Plan.Booked (p : Plan) (H A : Nat) : Prop :=
  ∀ d, d < H → A * (p.block d).length < (p.seats d + 1) * (p.fee d + 1)

theorem Plan.quality_of_comm (comm : PublicGoods.CommitteeBound s U C)
    (bound : p.Booked H (C*T)) : p.Quality s U T H := by
  intro d hd W hW
  obtain ⟨X,sub,cap,hx⟩ := comm W (p.seats d)
  refine ⟨X,fun j hj => sub hj,cap,?_⟩
  intro j hj
  rw [same_count]
  apply Nat.le_of_lt_succ
  have h := Nat.le_trans (hx j hj) (Nat.mul_le_mul_left C hW)
  rw [Nat.mul_comm (p.block d).length T, ← Nat.mul_assoc] at h
  have lt := Nat.lt_of_le_of_lt h (bound d hd)
  exact Nat.lt_of_mul_lt_mul_left lt

theorem transfer [DecidableEq G] (comm : PublicGoods.CommitteeBound s U C)
    (online : p.Online H) (bound : p.Booked H (C*T))
    (horizon : U.length + p.spend H ≤ H)
    (paths : ∀ d, d ≤ H → p.PathBound d B) :
    ∃ N, PublicGoods.stable s P U N T B := by
  obtain ⟨_, stable⟩ := repair_le (P := P) online (Plan.quality_of_comm comm bound) horizon paths
  exact convert stable

end Walras.Menus
