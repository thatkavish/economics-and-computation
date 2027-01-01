module
public import Support.Binary.Upper
public import Support.Binary.Implement

/-!
# Exact deterministic and unrestricted binary revenue

Attainment and the upper bound use separate arguments. The maximum ranges
over only six or eight explicit rows, depending on the allocation restriction.
-/
@[expose] public section
namespace Support.Binary
open Lean Grind Std OrderedRing
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
private theorem bestRow (w p : Four K) (ps : List (Four K)) :
    ∃ q ∈ p::ps, ∀ r ∈ p::ps, value w r ≤ value w q := by
  induction ps generalizing p with
  | nil => exact ⟨p,by simp,by simp⟩
  | cons a ps ih =>
    obtain ⟨q,hq,h⟩ := ih a
    rcases (Std.le_total : value w p ≤ value w q ∨ value w q ≤ value w p) with h₁|h₁
    · refine ⟨q,List.mem_cons_of_mem _ hq,fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl|h₂
      · exact h₁
      exact h r h₂
    · refine ⟨p,by simp,fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl|h₂
      · exact Std.le_refl _
      exact Std.le_trans (h r h₂) h₁

private theorem achieve {a c t : K} {w : Four K} {pure : Bool}
    {ps : List (Four K)} (hw : valid a c t w)
    (hn : ps ≠ []) (hd : ∀ p ∈ det a c t, p ∈ ps)
    (hm : pure = false → ∀ p ∈ mix a c t, p ∈ ps)
    (impl : ∀ p ∈ ps, ∃ m, Permitted pure (plane K) m ∧ SellerTies m ∧
      value w p ≤ revenue (μ a c t w) m) :
    Exact pure (μ a c t w) w ps := by
  have hx : ∃ p ∈ ps, ∀ q ∈ ps, value w q ≤ value w p := by
    cases ps with
    | nil => contradiction
    | cons p ps => exact bestRow w p ps
  obtain ⟨p,hp,htop⟩ := hx
  obtain ⟨m,hvalid,hties,hpay⟩ := impl p hp
  have maxRule : ∀ d, Permitted pure (plane K) d → revenue (μ a c t w) d ≤ value w p := by
    intro d hv
    apply upper hw (fun q hq => htop _ (hd _ hq)) d hv.1
    by_cases h : pure = true
    · exact Or.inl (hv.2 h)
    exact Or.inr (fun q hq => htop _ (hm (by cases pure <;> simp_all) q hq))
  refine ⟨p,hp,htop,⟨m,hvalid,hties,Std.le_antisymm (maxRule m hvalid) hpay⟩,?_⟩
  intro d hv
  have hnonneg : ∀ z ∈ μ a c t w, 0 ≤ z.2 := by
    simp [μ]
    exact hw.2.2.2.2
  obtain ⟨d',hd',hge,hdet⟩ := complete hnonneg hv.1
  exact Std.le_trans hge (maxRule d' ⟨hd',fun h => hdet (hv.2 h)⟩)

/-- Exact finite optimal auctions for every dependence structure and both
allocation classes. Full truthfulness is needed only of the constructed menus. -/
theorem exact_binary : BinaryClaim K := by
  intro a c t w hw
  constructor
  · apply achieve hw (by simp [det]) (fun _ h => h) (by simp)
    exact implement_det hw
  · apply achieve hw (by simp [mix]) (fun _ h => List.mem_append_right _ h)
      (fun _ _ h => List.mem_append_left _ h)
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact implement_mix hw p h
    obtain ⟨m,hm,ht,hr⟩ := implement_det hw p h
    exact ⟨m,⟨hm.1,by simp⟩,ht,hr⟩

end Support.Binary
