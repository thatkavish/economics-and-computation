module
public import Support.Binary.Statement

/-!
# Endpoint bounds on the binary utility region

At each level k the feasible (x,y) form a rectangle. Maximize first
over its edges, then interpolate along k between 0 and t.
-/
public section
namespace Support.Binary
open Lean Grind Std OrderedRing

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

private theorem line {k t C S R : K} (ht : 0 < t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (h0 : C ≤ R) (h1 : C + S*t ≤ R) : C + S*k ≤ R := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp
  have lo := mul_le_mul_of_nonneg_left h0 (show 0 ≤ t-k by grind)
  have hi := mul_le_mul_of_nonneg_left h1 hk
  grind

/-- On the face x = 1-k, the three vertex bounds suffice. -/
theorem face {x y k t A B G R : K} (ht : 0 < t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (hx : x = 1-k) (hy : 0 ≤ y) (hy' : y ≤ t-k)
    (h1 : A ≤ R) (h3 : A+B*t ≤ R) (h5 : A*(1-t)+G*t ≤ R) :
    A*x+B*y+G*k ≤ R := by
  subst x
  rcases (Std.le_total : 0 ≤ B ∨ B ≤ 0) with hb|hb
  · have edge := mul_le_mul_of_nonneg_left hy' hb
    have bound := line (S := G-A-B) ht hk hkt h3 (by grind)
    grind
  · have edge := mul_le_mul_of_nonneg_left hb hy
    have bound := line (S := G-A) ht hk hkt h1 (by grind)
    grind

/-- Four vertices at level zero and two at level t bound the whole region. -/
theorem wedge {x y k t A B G R : K} (ht : 0 < t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1-k) (hy : 0 ≤ y) (hy' : y ≤ t-k)
    (h0 : 0 ≤ R) (h1 : A ≤ R) (h2 : B*t ≤ R) (h3 : A+B*t ≤ R)
    (h4 : G*t ≤ R) (h5 : A*(1-t)+G*t ≤ R) :
    A*x+B*y+G*k ≤ R := by
  rcases (Std.le_total : 0 ≤ A ∨ A ≤ 0) with ha|ha
  · have edge := mul_le_mul_of_nonneg_left hx' ha
    have bound := face ht hk hkt rfl hy hy' h1 h3 h5
    grind
  · have edge := mul_le_mul_of_nonneg_left ha hx
    have bound := face (B := B) (G := G) ht hk hkt rfl hy hy' h0 (by grind) (by grind)
    grind

end Support.Binary
