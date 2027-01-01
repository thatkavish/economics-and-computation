module
public import Support.Mixture

/-!
# Incentive bounds without normalization

A global completion permits the auxiliary reports (h, a - g) and (a - g, h)
even when the low value a is below the gap g. They are actual axis types
when a = g. All bounds on payments are multiplied by g.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

open OrderedRing

structure Envelope (a h g : K) (m : Rule K) (r : Rents K) : Prop where
  c : g * (m (a,a)).p ≤ a*r.T
  d₁ : g * (m (h,a)).p ≤ g*h + a*r.e - h*r.d₁
  d₂ : g * (m (a,h)).p ≤ g*h + a*r.e - h*r.d₂
  e : g * (m (h,h)).p ≤ g*(2*h-r.e)
  o : g * (m (0,0)).p ≤ 0
  a₁ : a = g → g * (m (a,0)).p ≤ a*r.b₁
  a₂ : a = g → g * (m (0,a)).p ≤ a*r.b₂
  b₁ : a = g → g * (m (h,0)).p ≤ g*(h-r.b₁)
  b₂ : a = g → g * (m (0,h)).p ≤ g*(h-r.b₂)

omit [Field K] [LT K] [LawfulOrderLT K] [OrderedRing K] in
private theorem capAt (x y : K) :
    ∃ z, z ≤ x ∧ z ≤ y ∧ (z=x ∨ z=y) := by
  rcases (Std.le_total : x ≤ y ∨ y ≤ x) with h|h
  · exact ⟨x, Std.le_refl _, h, Or.inl rfl⟩
  · exact ⟨y, h, Std.le_refl _, Or.inr rfl⟩

/-- A deviation yields a linear bound on truthful rent. -/
theorem rent {m : Rule K} (hm : Truthful (plane K) m) (x y u v : K) :
    util (u,v) (m (u,v)) + (x-u)*(m (u,v)).x + (y-v)*(m (u,v)).y ≤
      util (x,y) (m (x,y)) := by
  have ic := hm.ic (x,y) trivial (u,v) trivial
  simp only [util] at *
  grind

private theorem times {g x : K} (hg : 0 ≤ g) (hl : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ g*x ∧ g*x ≤ g := by
  have hh := mul_le_mul_of_nonneg_left hu hg
  exact ⟨mul_nonneg hg hl, by grind⟩

private theorem side_bounds {g u v U t t' z z' b d e : K}
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hvu : u + g*z' ≤ v)
    (hz' : 0 ≤ z') (ht : t ≤ g) (ht' : 0 ≤ t')
    (hvc : t ≤ v) (huc : t-t' ≤ u)
    (hz : 0 ≤ z ∧ z ≤ g) (hU : v+z ≤ U) (hv : U-g ≤ v)
    (hb : b ≤ g ∧ b ≤ u ∧ (b=g ∨ b=u))
    (hd : d ≤ g ∧ d ≤ v ∧ (d=g ∨ d=v))
    (he : e ≤ 2*g ∧ e ≤ U ∧ (e=2*g ∨ e=U)) :
    Side g e b d ∧ t ≤ d ∧ t-t' ≤ b ∧ z ≤ e-d := by
  have hnm := mul_nonneg hg hz'
  have hx : u ≤ v := by grind
  constructor
  · constructor <;> grind
  grind

private theorem high_payment {a h g d e x y p : K}
    (ha : 0 ≤ a) (hh : g=h-a) (hg : 0 ≤ g)
    (hx : x ≤ 1) (hu : d ≤ h*x+a*y-p) (hz : g*y ≤ e-d) :
    g*p ≤ g*h+a*e-h*d := by
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ h by grind)
  have h₂ := mul_le_mul_of_nonneg_left (show p ≤ h+a*y-d by grind) hg
  have h₃ := mul_le_mul_of_nonneg_left hz ha
  have h₄ := congrArg (· * d) hh
  grind

private theorem single_payment {a h g x y p q b u : K}
    (ha : 0 ≤ a) (hh : g=h-a) (hg : 0 ≤ g) (he : a=g)
    (hx : x ≤ 1) (hy : y ≤ 1) (hp : 0 ≤ a*x-p) (hq : u=h*y-q)
    (hi : a*x-p + g*x ≤ u)
    (hb : b ≤ g ∧ b ≤ u ∧ (b=g ∨ b=u)) :
    g*p ≤ a*b ∧ g*q ≤ g*(h-b) := by
  have ht := mul_le_mul_of_nonneg_left hx hg
  have ht' := mul_le_mul_of_nonneg_left hy (show 0 ≤ h by grind)
  have hxg : a*x = g*x := by rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (show p ≤ b by grind) hg
  have h₂ := mul_le_mul_of_nonneg_left (show q ≤ h-b by grind) hg
  rw [he]
  exact ⟨h₁,h₂⟩

private theorem oriented {a h g e : K} (ha : 0 ≤ a) (hgap : g=h-a)
    (hg : 0 ≤ g) {m : Rule K} (hm : Truthful (plane K) m)
    (he : e ≤ 2*g ∧ e ≤ util (h,h) (m (h,h)) ∧
          (e=2*g ∨ e=util (h,h) (m (h,h)))) :
    ∃ b d : K, Side g e b d ∧ g*(m (a,a)).x ≤ d ∧
      g*(m (a,a)).x - g*(m (a,a)).y ≤ b ∧
      g*(m (h,a)).p ≤ g*h+a*e-h*d ∧
      (a=g → g*(m (a,0)).p ≤ a*b ∧ g*(m (h,0)).p ≤ g*(h-b)) := by
  subst g
  let u := util (h,a-(h-a)) (m (h,a-(h-a)))
  let v := util (h,a) (m (h,a))
  let U := util (h,h) (m (h,h))
  obtain ⟨b,hb⟩ := capAt (h-a) u
  obtain ⟨d,hd⟩ := capAt (h-a) v
  have c := hm.box (a,a) trivial
  have f := hm.box (h,a) trivial
  have t := hm.box (h,h) trivial
  have tx := times hg c.1 c.2.1
  have ty := times hg c.2.2.1 c.2.2.2
  have dz := times hg f.2.2.1 f.2.2.2
  have ez := times hg t.2.2.1 t.2.2.2
  have ic := hm.ir (a,a) trivial
  have huv : u + (h-a)*(m (h,a-(h-a))).y ≤ v := by
    have := rent hm h a h (a-(h-a))
    grind
  have hv : (h-a)*(m (a,a)).x ≤ v := by
    have := rent hm h a a a
    grind
  have hu : (h-a)*(m (a,a)).x - (h-a)*(m (a,a)).y ≤ u := by
    have := rent hm h (a-(h-a)) a a
    grind
  have ht : v + (h-a)*(m (h,a)).y ≤ U := by
    have := rent hm h h h a
    grind
  have hr : U-(h-a) ≤ v := by
    have := rent hm h a h h
    grind
  obtain ⟨hs,hx,hy,hz⟩ := side_bounds hg (hm.ir _ trivial) huv
    (hm.box (h,a-(h-a)) trivial).2.2.1 tx.2 ty.1 hv hu dz ht hr hb hd he
  refine ⟨b,d,hs,hx,hy,high_payment ha rfl hg f.2.1 hd.2.1 hz,?_⟩
  intro h₀
  have hb' : b ≤ h-a ∧ b ≤ util (h,0) (m (h,0)) ∧
      (b=h-a ∨ b=util (h,0) (m (h,0))) := by
    dsimp only [u] at hb
    rw [show a-(h-a) = 0 by grind] at hb
    exact hb
  have hi := rent hm h 0 a 0
  have hir := hm.ir (a,0) trivial
  simp only [util] at hi hir
  apply single_payment ha rfl hg h₀ (hm.box (a,0) trivial).2.1 (hm.box (h,0) trivial).2.1
    (u := util (h,0) (m (h,0))) _ _ _ hb'
  · grind
  · simp [util]; grind
  · simp [util]; grind

private def swap (m : Rule K) : Rule K :=
  fun v => ⟨(m (v.2,v.1)).y, (m (v.2,v.1)).x, (m (v.2,v.1)).p⟩

private theorem swapped {m : Rule K} (hm : Truthful (plane K) m) :
    Truthful (plane K) (swap m) := by
  constructor
  · intro v _
    have h := hm.box (v.2,v.1) trivial
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  · intro v _
    have h := hm.ir (v.2,v.1) trivial
    simp only [util, swap] at *
    grind
  · intro v _ t _
    have h := hm.ic (v.2,v.1) trivial (t.2,t.1) trivial
    simp only [util, swap] at *
    grind

/-- Extract simultaneous payment bounds and the four C constraints. -/
theorem bounds {a h : K} (ha : 0 ≤ a) (hh : a < h)
    {m : Rule K} (hm : Truthful (plane K) m) :
    ∃ r, Admissible (h-a) r ∧ Envelope a h (h-a) m r := by
  have hg : 0 ≤ h-a := by grind
  obtain ⟨e,he⟩ := capAt (2*(h-a)) (util (h,h) (m (h,h)))
  have he' : e ≤ 2*(h-a) ∧ e ≤ util (h,h) (swap m (h,h)) ∧
      (e=2*(h-a) ∨ e=util (h,h) (swap m (h,h))) := by
    simp only [util,swap] at he ⊢
    grind
  obtain ⟨b₁,d₁,h₁,tx,ux,p₁,s₁⟩ := oriented ha rfl hg hm he
  obtain ⟨b₂,d₂,h₂,ty,uy,p₂,s₂⟩ := oriented ha rfl hg (swapped hm) he'
  simp only [swap] at ty uy p₂ s₂
  let T := (h-a)*(m (a,a)).x + (h-a)*(m (a,a)).y
  have ir := hm.ir (a,a) trivial
  have hT : T ≤ e := by
    have t := rent hm h h a a
    have c := hm.box (a,a) trivial
    have cx := times hg c.1 c.2.1
    have cy := times hg c.2.2.1 c.2.2.2
    grind
  have pc : (h-a)*(m (a,a)).p ≤ a*T := by
    simp only [util] at ir
    have := mul_le_mul_of_nonneg_left ir hg
    grind
  have pe : (h-a)*(m (h,h)).p ≤ (h-a)*(2*h-e) := by
    have t := hm.box (h,h) trivial
    have hn : 0 ≤ h := by grind
    have hx := mul_le_mul_of_nonneg_left t.2.1 hn
    have hy := mul_le_mul_of_nonneg_left t.2.2.2 hn
    have hu := he.2.1
    simp only [util] at hu
    exact mul_le_mul_of_nonneg_left (by grind) hg
  have po : (h-a)*(m (0,0)).p ≤ 0 := by
    have ho := hm.ir (0,0) trivial
    simp only [util] at ho
    exact mul_nonpos_of_nonneg_of_nonpos hg (by grind)
  refine ⟨⟨b₁,b₂,d₁,d₂,e,T⟩, ⟨h₁,h₂,hT,?_,?_,?_⟩,
    ⟨pc,p₁,p₂,pe,po,fun h => (s₁ h).1,fun h => (s₂ h).1,
      fun h => (s₁ h).2,fun h => (s₂ h).2⟩⟩
  all_goals dsimp only [T] <;> grind

end Support
