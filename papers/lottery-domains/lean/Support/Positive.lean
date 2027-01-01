module
public import Support.Prices
public import Support.Bounds

/-!
# Pointwise domination by a mixture, then a single optimal menu

The same table proves the binary and equally spaced cases. All tests below
use a common price triple for all reports in each deterministic menu.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

open Tag OrderedRing

def Allowed (a h x : K) : Prop := x=a ∨ x=h ∨ (x=0 ∧ a=h-a)

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem total_mass {w : Tag → K} {r : Rents K} {g : K} (hw : Moments g r w) :
    dot w (fun _ => 1) = g := by
  have h := hw.mass
  simp only [mid,top,dot] at *
  grind

private theorem center {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    a*r.T ≤ dot w (fun i => (menu a h i (a,a)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceC ha hh))
  have ht := mul_le_mul_of_nonneg_left hw.cover ha
  simp only [dot,row,top] at ht ⊢
  grind

private theorem high₁ {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    (h-a)*h+a*r.e-h*r.d₁ ≤ dot w (fun i => (menu a h i (h,a)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceD₁ ha hh))
  have hd := mul_le_mul_of_nonneg_left hw.d₁ (show 0 ≤ h by grind)
  rw [← hw.e]
  have hm := congrArg (· * h) hw.mass
  simp only [dot,row,mid,top] at hd hm ⊢
  grind

private theorem high₂ {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    (h-a)*h+a*r.e-h*r.d₂ ≤ dot w (fun i => (menu a h i (a,h)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceD₂ ha hh))
  have hd := mul_le_mul_of_nonneg_left hw.d₂ (show 0 ≤ h by grind)
  rw [← hw.e]
  have hm := congrArg (· * h) hw.mass
  simp only [dot,row,mid,top] at hd hm ⊢
  grind

private theorem highest {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    (h-a)*(2*h-r.e) ≤ dot w (fun i => (menu a h i (h,h)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceE ha hh))
  rw [← hw.e]
  have hm := congrArg (· * h) hw.mass
  simp only [dot,row,mid,top] at hm ⊢
  grind

private theorem axisA₁ {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    a*r.b₁ ≤ dot w (fun i => (menu a h i (a,0)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceA₁ ha hh))
  rw [← hw.b₁]
  simp only [dot,row]
  grind

private theorem axisA₂ {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    a*r.b₂ ≤ dot w (fun i => (menu a h i (0,a)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceA₂ ha hh))
  rw [← hw.b₂]
  simp only [dot,row]
  grind

private theorem axisB₁ {a h : K} (ha : 0 ≤ a) (hh : h=2*a)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    (h-a)*(h-r.b₁) ≤ dot w (fun i => (menu a h i (h,0)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceB₁ ha hh))
  rw [← hw.b₁]
  have hm := congrArg (· * h) hw.mass
  simp only [dot,row,mid,top] at hm ⊢
  grind

private theorem axisB₂ {a h : K} (ha : 0 ≤ a) (hh : h=2*a)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    (h-a)*(h-r.b₂) ≤ dot w (fun i => (menu a h i (0,h)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceB₂ ha hh))
  rw [← hw.b₂]
  have hm := congrArg (· * h) hw.mass
  simp only [dot,row,mid,top] at hm ⊢
  grind

private theorem origin {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {w : Tag → K} {r : Rents K} (hw : Moments (h-a) r w) :
    0 ≤ dot w (fun i => (menu a h i (0,0)).p) := by
  refine Std.le_trans ?_ (Tag.mono hw.nonneg (priceO ha hh))
  simp only [dot,row]
  grind

/-- A stronger conclusion than prior-by-prior optimality. The weights
depend on the input mechanism alone and work for every type at once. -/
theorem dominate {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {m : Rule K} (hm : Truthful (plane K) m) :
    ∃ w : Tag → K, (∀ i, 0 ≤ w i) ∧ dot w (fun _ => 1) = h-a ∧
      ∀ x y, Allowed a h x → Allowed a h y →
        (h-a)*(m (x,y)).p ≤ dot w (fun i => (menu a h i (x,y)).p) := by
  obtain ⟨r,hr,hb⟩ := bounds ha hh hm
  obtain ⟨w,hw⟩ := mixture hr
  refine ⟨w, hw.nonneg, total_mass hw, ?_⟩
  rintro x y (rfl|rfl|⟨rfl,hx⟩) (rfl|rfl|⟨rfl,hy⟩)
  · exact Std.le_trans hb.c (center ha hh hw)
  · exact Std.le_trans hb.d₂ (high₂ ha hh hw)
  · exact Std.le_trans (hb.a₁ hy) (axisA₁ ha hh hw)
  · exact Std.le_trans hb.d₁ (high₁ ha hh hw)
  · exact Std.le_trans hb.e (highest ha hh hw)
  · exact Std.le_trans (hb.b₁ hy) (axisB₁ ha (by grind) hw)
  · exact Std.le_trans (hb.a₂ hx) (axisA₂ ha hh hw)
  · exact Std.le_trans (hb.b₂ hx) (axisB₂ ha (by grind) hw)
  · exact Std.le_trans hb.o (origin ha hh hw)

/-- A maximum is attained by one of the nine stated prices for an arbitrary
list of atoms. Inputs can be correlated, repeated, absent or of weight zero. -/
theorem grid {a h : K} (ha : 0 ≤ a) (hh : a < h) (μ : Law K)
    (hμ : OnSquare (Allowed a h) μ) :
    ∃ i, Winner μ (menu a h i) := by
  apply Tag.choose (menu a h) (menu_ok a h) (fun z hz => (hμ z hz).1)
  intro m hm
  obtain ⟨w,hw,he,hp⟩ := dominate ha hh hm
  exact ⟨w,h-a,by grind,hw,he,fun z hz => hp _ _ (hμ z hz).2.1 (hμ z hz).2.2⟩

/-- The equally spaced positive direction with an explicit finite catalogue. -/
theorem equal_spacing {a : K} (ha : 0 < a) (μ : Law K)
    (hμ : OnSquare (fun x => x=0 ∨ x=a ∨ x=2*a) μ) :
    ∃ i, Winner μ (menu a (2*a) i) := by
  apply grid (Std.le_of_lt ha) (by grind)
  intro z hz
  obtain ⟨hw,hx,hy⟩ := hμ z hz
  exact ⟨hw,by unfold Allowed; grind,by unfold Allowed; grind⟩

private theorem binary_grid {S : K → Prop} (hs : ∀ x, S x → 0 ≤ x)
    (l h : K) (hc : ∀ x, S x → x=l ∨ x=h) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ ∀ x, S x → Allowed a b x := by
  by_cases h₀ : ∃ x, S x
  · obtain ⟨u,hu⟩ := h₀
    by_cases h₁ : ∃ y, S y ∧ y ≠ u
    · obtain ⟨v,hv,hvu⟩ := h₁
      have e₁ := hc u hu
      have e₂ := hc v hv
      by_cases h₂ : u < v
      · refine ⟨u,v,hs u hu,h₂,fun x hx => ?_⟩
        have := hc x hx
        unfold Allowed
        grind
      refine ⟨v,u,hs v hv,by grind,fun x hx => ?_⟩
      have := hc x hx
      unfold Allowed
      grind
    refine ⟨u,u+1,hs u hu,by grind,fun x hx => Or.inl ?_⟩
    exact Classical.byContradiction (fun hne => h₁ ⟨x,hx,hne⟩)
  exact ⟨0,1,by grind,by grind,fun x hx => False.elim (h₀ ⟨x,hx⟩)⟩

theorem positive (S : K → Prop) (hs : ∀ x, S x → 0 ≤ x) (h : Good S) : Universal S := by
  intro μ hμ
  rcases h with ⟨l,b,hc⟩ | ⟨a,ha,hc⟩
  · obtain ⟨a,h,ha,hh,hf⟩ := binary_grid hs l b hc
    have hg : OnSquare (Allowed a h) μ := fun z hz =>
      ⟨(hμ z hz).1,hf _ (hμ z hz).2.1,hf _ (hμ z hz).2.2⟩
    obtain ⟨i,hi⟩ := grid ha hh μ hg
    exact ⟨_,hi⟩
  · obtain ⟨i,hi⟩ := equal_spacing ha μ (fun z hz =>
      ⟨(hμ z hz).1,hc _ (hμ z hz).2.1,hc _ (hμ z hz).2.2⟩)
    exact ⟨_,hi⟩

end Support
