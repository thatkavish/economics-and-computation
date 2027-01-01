module
public import Support.Binary.Statement
public import Support.Bounds

/-!
# Incentive reduction for a binary rectangle

We keep the original probabilities p and q of item one at L and J.
A deterministic rule constrains these even if the utility reduction would
introduce fractional probabilities. This preserves a sharp deterministic bound.
-/
@[expose] public section
namespace Support.Binary
open Lean Grind Std OrderedRing
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- The auxiliary parameter b is the low second value divided by its gap. -/
def base (a c t : K) (w : Four K) : K :=
  (a+1)*w.i+(c+t)*w.j+(a+c+1+t)*w.e

def first (a : K) (w : Four K) : K := a*(w.l+w.j)-w.i-w.e
def second (b : K) (w : Four K) : K := b*(w.l+w.i)-w.j-w.e
def shared (a b : K) (w : Four K) : K := b*w.i+a*w.j-w.e

structure Reduced (a b c t : K) (w : Four K) (m : Rule K) (x y k : K) : Prop where
  hk : 0 ≤ k
  kt : k ≤ t
  hx : 0 ≤ x
  xu : x ≤ 1-k
  hy : 0 ≤ y
  yu : y ≤ t-k
  lp : (m (a,c)).x ≤ x
  jp : (m (a,c+t)).x ≤ x+k
  bound : revenue (μ a c t w) m ≤ base a c t w +
    first a w*x + second b w*y + shared a b w*k -
    w.l*a*(x-(m (a,c)).x) - w.j*a*(x+k-(m (a,c+t)).x)

omit [Field K] [LT K] [LawfulOrderLT K] [OrderedRing K] in
private theorem maxOf (x y : K) : ∃ z, x ≤ z ∧ y ≤ z ∧ (z=x ∨ z=y) := by
  rcases (Std.le_total : x ≤ y ∨ y ≤ x) with h|h
  · exact ⟨y,h,Std.le_refl _,Or.inr rfl⟩
  · exact ⟨x,Std.le_refl _,h,Or.inl rfl⟩

/-- Keep only the inequalities which matter for the three parameters. -/
private theorem reduce_rents {p q r s H T U t : K}
    (ht : 0 < t) (pp : 0 ≤ p) (qq : 0 ≤ q)
    (ip : p ≤ H) (iq : t*q ≤ T) (ir : H+t*r ≤ U) (is' : T+s ≤ U)
    (d₁ : H ≤ 1) (d₂ : T ≤ t) (d₃ : U ≤ H+t) (d₄ : U ≤ T+1)
    (diag : p+t*q ≤ U) :
    ∃ x y k, 0 ≤ k ∧ k ≤ t ∧ 0 ≤ x ∧ x ≤ 1-k ∧ 0 ≤ y ∧ y ≤ t-k ∧
      p ≤ x ∧ t*q ≤ y ∧ t*r ≤ y+k ∧ s ≤ x+k ∧ x ≤ H ∧ y ≤ T ∧ U=x+y+k := by
  obtain ⟨x,hx,hx',cx⟩ := maxOf p (U-t)
  obtain ⟨y,hy,hy',cy⟩ := maxOf (t*q) (U-1)
  have hn := mul_nonneg (Std.le_of_lt ht) qq
  refine ⟨x,y,U-x-y,?_⟩
  grind

private theorem weighted {a b c t x y k : K} {w : Four K} {m : Rule K}
    (hw : valid a c t w)
    (hl : (m (a,c)).p ≤ a*(m (a,c)).x+b*y)
    (hi : (m (a+1,c)).p ≤ a+1+b*(y+k)-x)
    (hj : (m (a,c+t)).p ≤ a*(m (a,c+t)).x+c+t-y)
    (he : (m (a+1,c+t)).p ≤ a+1+c+t-x-y-k) :
    revenue (μ a c t w) m ≤ base a c t w +
      first a w*x + second b w*y + shared a b w*k -
      w.l*a*(x-(m (a,c)).x) - w.j*a*(x+k-(m (a,c+t)).x) := by
  obtain ⟨_,_,_,_,l,i,j,e⟩ := hw
  have h₁ := mul_le_mul_of_nonneg_left hl l
  have h₂ := mul_le_mul_of_nonneg_left hi i
  have h₃ := mul_le_mul_of_nonneg_left hj j
  have h₄ := mul_le_mul_of_nonneg_left he e
  simp only [revenue,μ,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    base,first,second,shared]
  grind

/-- The bound is stated with first-coordinate deficits at L,J retained. -/
theorem reduce {a b c t : K} {w : Four K} {m : Rule K} (hw : valid a c t w)
    (hb : 0 ≤ b) (hc : c=b*t) (hm : Truthful (plane K) m) :
    ∃ x y k, Reduced a b c t w m x y k := by
  let l := m (a,c)
  let i := m (a+1,c)
  let j := m (a,c+t)
  let e := m (a+1,c+t)
  let u := util (a,c) l
  let H := util (a+1,c) i-u
  let T := util (a,c+t) j-u
  let U := util (a+1,c+t) e-u
  have ht := hw.2.2.1
  have bl : feasible l := hm.box _ trivial
  have bi : feasible i := hm.box _ trivial
  have bj : feasible j := hm.box _ trivial
  have be : feasible e := hm.box _ trivial
  have h₁ : l.x ≤ H := by
    have := rent hm (a+1) c a c
    grind
  have h₂ : t*l.y ≤ T := by
    have := rent hm a (c+t) a c
    grind
  have h₃ : H+t*i.y ≤ U := by
    have := rent hm (a+1) (c+t) (a+1) c
    grind
  have h₄ : T+j.x ≤ U := by
    have := rent hm (a+1) (c+t) a (c+t)
    grind
  have d₁ : H ≤ 1 := by
    have := rent hm a c (a+1) c
    have := bi.2.1
    grind
  have d₂ : T ≤ t := by
    have := rent hm a c a (c+t)
    have := mul_le_mul_of_nonneg_left bj.2.2.2 (Std.le_of_lt ht)
    grind
  have d₃ : U ≤ H+t := by
    have := rent hm (a+1) c (a+1) (c+t)
    have := mul_le_mul_of_nonneg_left be.2.2.2 (Std.le_of_lt ht)
    grind
  have d₄ : U ≤ T+1 := by
    have := rent hm a (c+t) (a+1) (c+t)
    have := be.2.1
    grind
  have diag : l.x+t*l.y ≤ U := by
    have := rent hm (a+1) (c+t) a c
    grind
  obtain ⟨x,y,k,hk,kt,hx,xu,hy,yu,lp,ly,iy,jp,xi,yj,eq⟩ :=
    reduce_rents ht bl.1 bl.2.2.1 h₁ h₂ h₃ h₄ d₁ d₂ d₃ d₄ diag
  refine ⟨x,y,k,⟨hk,kt,hx,xu,hy,yu,lp,jp,weighted hw ?_ ?_ ?_ ?_⟩⟩
  all_goals
    have hu : 0 ≤ u := hm.ir _ trivial
    clear h₁ h₂ h₃ h₄ d₁ d₂ d₃ d₄ diag
  · have h := mul_le_mul_of_nonneg_left ly hb
    have := congrArg (· * l.y) hc
    change l.p ≤ a*l.x+b*y
    simp only [u,util] at hu
    grind
  · have h := mul_le_mul_of_nonneg_left iy hb
    have := congrArg (· * i.y) hc
    have := mul_le_mul_of_nonneg_left bi.2.1 (show 0 ≤ a+1 by have := hw.1; grind)
    change i.p ≤ a+1+b*(y+k)-x
    simp only [H,util] at xi
    grind
  · have h := mul_le_mul_of_nonneg_left bj.2.2.2 (show 0 ≤ c+t by have := hw.2.1; grind)
    change j.p ≤ a*j.x+c+t-y
    simp only [T,util] at yj
    grind
  · have := mul_le_mul_of_nonneg_left be.2.1 (show 0 ≤ a+1 by have := hw.1; grind)
    have := mul_le_mul_of_nonneg_left be.2.2.2 (show 0 ≤ c+t by have := hw.2.1; grind)
    change e.p ≤ a+1+c+t-x-y-k
    simp only [U,util] at eq
    grind

end Support.Binary
