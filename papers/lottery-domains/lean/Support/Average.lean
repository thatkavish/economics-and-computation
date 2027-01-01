module
public import Support.Menu

/-!
# From a typewise payment certificate to a winning rule

First complete the finite menu of positive atoms. The mixture certificate
can depend on this completed competitor. The best tag depends only on the law.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

open OrderedRing

theorem revenue_le {μ : Law K} {m d : Rule K} (hw : ∀ z ∈ μ, 0 ≤ z.2)
    (hd : ∀ v, active μ v → (m v).p ≤ (d v).p) : revenue μ m ≤ revenue μ d := by
  induction μ with
  | nil => exact Std.le_refl _
  | cons z zs ih =>
    simp only [revenue, List.map_cons, List.sum_cons]
    apply OrderedAdd.add_le_add
    · have hz := hw z (by simp)
      by_cases h : 0 < z.2
      · exact mul_le_mul_of_nonneg_left (hd z.1 ⟨z.2, by simp, h⟩) hz
      have hh : z.2 = 0 := by grind
      simp only [hh, Semiring.zero_mul, Std.le_refl]
    · apply ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      rintro v ⟨w, hw', hp⟩
      exact hd v ⟨w, List.mem_cons_of_mem _ hw', hp⟩

theorem complete {μ : Law K} {m : Rule K} (hw : ∀ z ∈ μ, 0 ≤ z.2)
    (hm : Truthful (active μ) m) :
    ∃ d, Truthful (plane K) d ∧ revenue μ m ≤ revenue μ d ∧
      (Deterministic (active μ) m → Deterministic (plane K) d) := by
  classical
  let os := (μ.filter (fun z => decide (0 < z.2))).map (fun z => m z.1)
  have mem : ∀ o, o ∈ os ↔ ∃ v, active μ v ∧ m v = o := by
    intro o
    simp only [os, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨z, ⟨hz, hp⟩, he⟩
      exact ⟨z.1, ⟨z.2,hz,hp⟩, he⟩
    · rintro ⟨v, ⟨w,hz,hp⟩, he⟩
      exact ⟨(v,w), ⟨hz,hp⟩, he⟩
  refine ⟨sell os, sell_truth _ ?_, revenue_le hw ?_, ?_⟩
  · intro o ho
    obtain ⟨v,hv,rfl⟩ := (mem o).mp ho
    exact hm.box v hv
  · intro v hv
    apply sell_bound os v (m v) ((mem _).mpr ⟨v,hv,rfl⟩) (hm.ir v hv)
    intro o ho
    obtain ⟨t,ht,rfl⟩ := (mem o).mp ho
    exact hm.ic v hv t ht
  · intro hdet v _
    rcases List.mem_cons.mp (sell_mem os v) with h|h
    · rw [h]; simp [pureOffer,exitOption]
    obtain ⟨t,ht,he⟩ := (mem _).mp h
    rw [← he]
    exact hdet t ht

/-- Row order is level zero, four level-one menus, four level-two menus.
Within each block the cheap-singleton flags are 00, 10, 01, 11. -/
inductive Tag where
  | X | M | P | Q | L | N | F | G | S

namespace Tag
open Tag

def row {A : Type} (x m p q l n f g s : A) : Tag → A
  | X => x | M => m | P => p | Q => q | L => l
  | N => n | F => f | G => g | S => s

def dot (w f : Tag → K) : K :=
  w X*f X + w M*f M + w P*f P + w Q*f Q + w L*f L +
    w N*f N + w F*f F + w G*f G + w S*f S

theorem mono {w f g : Tag → K} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    dot w f ≤ dot w g := by
  unfold dot
  repeat' first | apply OrderedAdd.add_le_add | exact mul_le_mul_of_nonneg_left (h _) (hw _)

section
omit [Field K] [LT K] [LawfulOrderLT K] [OrderedRing K]
private theorem argmax (f : Tag → K) (l : List Tag) :
    ∃ i, ∀ j ∈ l, f j ≤ f i := by
  induction l with
  | nil => exact ⟨X, by simp⟩
  | cons a l ih =>
    obtain ⟨i,h⟩ := ih
    rcases (Std.le_total : f i ≤ f a ∨ f a ≤ f i) with ha|ha
    · refine ⟨a, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|hh
      · exact Std.le_refl _
      exact Std.le_trans (h j hh) ha
    · refine ⟨i, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|hh
      · exact ha
      exact h j hh

theorem maximum (f : Tag → K) : ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,h⟩ := argmax f [X,M,P,Q,L,N,F,G,S]
  exact ⟨i, fun j => h j (by cases j <;> simp)⟩

end

section
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
private theorem dot_step (w f g : Tag → K) (s : K) :
    dot w (fun i => s * f i + g i) = s * dot w f + dot w g := by
  unfold dot
  grind

private theorem const_dot (w : Tag → K) (s : K) :
    dot w (fun _ => s) = dot w (fun _ => 1) * s := by
  unfold dot
  grind

end

theorem integrate {μ : Law K} {w : Tag → K} {d : Tag → Rule K} {k : K} {m : Rule K}
    (h : ∀ z ∈ μ, 0 ≤ z.2 ∧ k * (m z.1).p ≤ dot w (fun i => (d i z.1).p)) :
    k * revenue μ m ≤ dot w (fun i => revenue μ (d i)) := by
  induction μ with
  | nil =>
    simp only [revenue, List.map_nil, List.sum_nil]
    rw [const_dot, Semiring.mul_zero, Semiring.mul_zero]
    exact Std.le_refl _
  | cons z zs ih =>
    obtain ⟨hz,hp⟩ := h z (by simp)
    have h₁ := mul_le_mul_of_nonneg_left hp hz
    have h₂ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [revenue, List.map_cons, List.sum_cons]
    change k * (z.2 * (m z.1).p + revenue zs m) ≤
      dot w (fun i => z.2 * (d i z.1).p + revenue zs (d i))
    rw [dot_step w (fun i => (d i z.1).p) (fun i => revenue zs (d i)) z.2]
    rw [Semiring.left_distrib, ← Semiring.mul_assoc, CommSemiring.mul_comm k z.2,
      Semiring.mul_assoc]
    exact OrderedAdd.add_le_add h₁ h₂

theorem choose {μ : Law K} (d : Tag → Rule K)
    (ok : ∀ i, Truthful (plane K) (d i) ∧ Deterministic (plane K) (d i) ∧ SellerTies (d i))
    (hw : ∀ z ∈ μ, 0 ≤ z.2)
    (cover : ∀ m, Truthful (plane K) m → ∃ (w : Tag → K) (k : K),
      0 < k ∧ (∀ i, 0 ≤ w i) ∧ dot w (fun _ => 1) = k ∧
      ∀ z ∈ μ, k * (m z.1).p ≤ dot w (fun i => (d i z.1).p)) :
    ∃ i, Winner μ (d i) := by
  obtain ⟨i,hi⟩ := maximum (fun j => revenue μ (d j))
  refine ⟨i, (ok i).1, (ok i).2.1, (ok i).2.2, fun m hm => ?_⟩
  obtain ⟨m',hm',hge,_⟩ := complete hw hm
  obtain ⟨w,k,hk,hn,he,hcov⟩ := cover _ hm'
  have hl := integrate (μ := μ) (w := w) (d := d) (k := k) (m := m')
    (fun z hz => ⟨hw z hz, hcov z hz⟩)
  have hu := mono (f := fun j => revenue μ (d j)) (g := fun _ => revenue μ (d i)) hn hi
  rw [const_dot, he] at hu
  exact Std.le_trans hge ((Field.IsOrdered.mul_le_mul_iff_of_pos_left hk).mp (Std.le_trans hl hu))

end Tag
end Support
