module
public import Support.Binary.Reduce
public import Support.Binary.Wedge

/-!
# The two binary revenue bounds

Translate posted revenues into bounds at the corners. The deterministic
proof uses only the original first-item assignments at L and J.
-/
@[expose] public section
namespace Support.Binary
open Lean Grind Std OrderedRing
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

private structure Corners (A B G l j t R : K) : Prop where
  x : 0 ≤ R
  p : A ≤ R
  q : B*t ≤ R
  s : A+B*t ≤ R
  u : (G-j)*t ≤ R
  v : (A-l)*(1-t)+G*t ≤ R

private theorem corners {a b c t W : K} {w : Four K} (hc : c=b*t)
    (h : ∀ p ∈ det a c t, value w p ≤ W) :
    Corners (first a w) (second b w) (shared a b w) (w.l*a) (w.j*a) t
      (W-base a c t w) := by
  subst c
  simp [det, value] at h
  unfold first second shared base
  constructor <;> grind

private theorem extra {a b c t W : K} {w : Four K} (hc : c=b*t)
    (h : ∀ p ∈ mix a c t, value w p ≤ W) :
    shared a b w*t ≤ W-base a c t w ∧
    first a w*(1-t)+shared a b w*t ≤ W-base a c t w := by
  subst c
  simp [mix, value] at h
  unfold first shared base
  grind

private theorem det_bound {x y k t A B G l j R p q : K}
    (h : Corners A B G l j t R)
    (ht : 0 < t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1-k) (hy : 0 ≤ y) (hy' : y ≤ t-k)
    (hl : 0 ≤ l) (hj : 0 ≤ j) (hp : p ≤ x) (hq : q ≤ x+k)
    (dp : p=0 ∨ p=1) (dq : q=0 ∨ q=1) :
    A*x+B*y+G*k-l*(x-p)-j*(x+k-q) ≤ R := by
  have h₁ := h.p
  have h₃ := h.s
  have h₅ := h.v
  have loss := mul_nonneg hj (show 0 ≤ x+k-q by grind)
  rcases dp with rfl|rfl
  · rcases dq with rfl|rfl
    · have hh := wedge (A := A-l-j) (G := G-j) ht hk hkt hx hx' hy hy' h.x
        (by grind) h.q (by grind) h.u (by grind)
      grind
    · have hh := face (A := A-l) (G := G) (B := B) (x := x) ht hk hkt
        (by grind) hy hy' (by grind) (by grind) h₅
      grind
  · have hx1 : x = 1 := by grind
    have hk0 : k = 0 := by grind
    have hh := face (G := A) (x := x) ht hk hkt (by grind) hy hy' h₁ h₃ (by grind)
    rw [hk0,hx1] at hh loss ⊢
    grind

private theorem unrestricted_bound {x y k t A B G l j R p q : K}
    (h : Corners A B G l j t R) (ex : G*t ≤ R ∧ A*(1-t)+G*t ≤ R)
    (ht : 0 < t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1-k) (hy : 0 ≤ y) (hy' : y ≤ t-k)
    (hl : 0 ≤ l) (hj : 0 ≤ j) (hp : p ≤ x) (hq : q ≤ x+k) :
    A*x+B*y+G*k-l*(x-p)-j*(x+k-q) ≤ R := by
  have hh := wedge ht hk hkt hx hx' hy hy' h.x h.p h.q h.s ex.1 ex.2
  have := mul_nonneg hj (show 0 ≤ x+k-q by grind)
  have := mul_nonneg hl (show 0 ≤ x-p by grind)
  grind

theorem upper {a c t W : K} {w : Four K} (hw : valid a c t w)
    (hd : ∀ p ∈ det a c t, value w p ≤ W)
    (m : Rule K) (hm : Truthful (plane K) m)
    (h : Deterministic (plane K) m ∨ ∀ p ∈ mix a c t, value w p ≤ W) :
    revenue (μ a c t w) m ≤ W := by
  have ht := hw.2.2.1
  let b := c/t
  have hb : 0 ≤ b := by
    unfold b
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg hw.2.1 (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt ht))
  have he : c = b*t := by unfold b; grind
  obtain ⟨x,y,k,r⟩ := reduce hw hb he hm
  have hc := corners he hd
  have hl := mul_nonneg hw.2.2.2.2.1 hw.1
  have hj := mul_nonneg hw.2.2.2.2.2.2.1 hw.1
  have hrev := r.bound
  rcases h with h|h
  · have hh := det_bound hc ht r.hk r.kt r.hx r.xu r.hy r.yu hl hj r.lp r.jp
      (h (a,c) trivial).1 (h (a,c+t) trivial).1
    grind
  · have hh := unrestricted_bound hc (extra he h) ht r.hk r.kt r.hx r.xu
      r.hy r.yu hl hj r.lp r.jp
    grind

end Support.Binary
