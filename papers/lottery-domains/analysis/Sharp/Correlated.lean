module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The sharp correlated two-good binary bound

We work directly with nonnegative masses, allowing any mass to vanish.
The proof uses a change of coordinates in the value rectangle and a
weighted combination of deterministic rows for each lottery row.
-/

@[expose] public section
namespace Sharp
namespace Correlated

/-- The cubic root gives a global upper bound for the diagonal case. -/
private theorem diagonal (ρ x : ℝ) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hre : ρ^3 - 3*ρ + 1 = 0) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    (1-2*x)*x^2 ≤ ρ/(3-2*ρ)*(1-2*x+x^2)*(2*x-x^2) := by
  have h : 0 < 3-2*ρ := by linarith
  have hh : 0 ≤ 2-ρ^2*x := by
    have hsq : ρ^2 ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hx]
  have eq : ρ * (ρ*(2-x)*(1-x)^2 - (3-2*ρ)*x*(1-2*x)) =
        (x-ρ)^2 * (2-ρ^2*x) := by
    calc
      _ = (x-ρ)^2 * (2-ρ^2*x) + (ρ*x-2*x^2)*(ρ^3-3*ρ+1) := by ring
      _ = _ := by rw [hre]; ring
  have b : 0 ≤ ρ*(2-x)*(1-x)^2 - (3-2*ρ)*x*(1-2*x) := by
    apply nonneg_of_mul_nonneg_right _ hr
    rw [eq]
    exact mul_nonneg (sq_nonneg _) hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ h]
  linarith only [mul_nonneg hx b]

/-- On the surface q = pr, balancing p and r keeps their sum fixed
and increases their product up to the square of their average. -/
private theorem boundary (ρ p r : ℝ) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hre : ρ^3 - 3*ρ + 1 = 0) (hp : 0 < p) (hs : 0 ≤ r) (hpr : p+r ≤ 1) :
    (1-p-r)*(p*r) ≤ ρ/(3-2*ρ)*(1-p-r+p*r)*(p+r-p*r) := by
  let x := (p+r)/2
  have xx : 2*x = p+r := by unfold x; ring
  have hx : 0 < x := by linarith
  have hw : p*r ≤ x^2 := by unfold x; nlinarith [sq_nonneg (p-r)]
  have hd := diagonal ρ x hr hr' hre hx.le (by linarith)
  have hG : 0 < ρ/(3-2*ρ) := div_pos hr (by linarith)
  have hpr' : 0 ≤ 1-2*x := by linarith
  have hw0 := mul_nonneg hp.le hs
  have h2 := mul_nonneg (mul_nonneg hG.le (sub_nonneg.mpr hw))
    (add_nonneg (mul_nonneg hpr' (show 0 ≤ 2*x by positivity))
      (mul_nonneg hw0 (sq_nonneg x)))
  rw [show 1-p-r = 1-2*x by linarith, ←xx]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  linarith only [mul_le_mul_of_nonneg_left hd hw0,h2]


/-- The first lottery row admits the smaller factor 9/8. -/
private theorem first (a c t i j e D : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (he : 0 ≤ e) (hD : 0 ≤ D)
    (h5 : (i+e)*(a+c+1) + j*(c+t) ≤ D)
    (h6 : (i+j+e)*(a+c+t) ≤ D) :
    (i+e)*(a+c+1) + j*(c+t+a*t) ≤ (1+1/8)*D := by
  rcases ha.eq_or_lt with h|ha'
  · subst a
    linarith only [h5,hD]
  have hn : 0 ≤ i+j+e := by positivity
  have hk : 0 ≤ 1-t := by linarith
  have haux : 8*a*t*(1-t) ≤ (a+t)*(a+1-t) := by
    rcases le_total (8*a) 1 with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg ht.le hk),
        sq_nonneg a, ha]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (t-1/2)),
        sq_nonneg (a-1/2)]
  have hden : 0 < a+1-t := by linarith
  have hd : (i+j+e)*(a+t) ≤ D := by linarith only [h6, mul_nonneg hn hc]
  apply le_of_mul_le_mul_left _ hden
  linarith only [mul_le_mul_of_nonneg_left h5 (mul_nonneg hk (show 0 ≤ a+1 by positivity)),
    mul_le_mul_of_nonneg_left h6 (mul_nonneg ha ht.le),
    mul_le_mul_of_nonneg_right haux hn, mul_le_mul_of_nonneg_left hd hden.le]

/-- Above q = pr we use deterministic rows 2 and 6. -/
private theorem above (p r q n s D γ : ℝ)
    (hp : 0 < p) (hr : 0 ≤ r) (hq : 0 ≤ q) (hq' : q < p) (hpr : p+r < 1)
    (hD : 0 ≤ D) (hg : 0 ≤ γ) (h : p*r ≤ q)
    (hb : (1-p-r)*(p*r) ≤ γ*(1-p-r+p*r)*(p+r-p*r))
    (h2 : (1-p-r+q)*n ≤ D) (h6 : (1-r)*s ≤ D) :
    (1-p-r)*r*n + (p-(1-r)*q)*s ≤ (1+γ)*(p+r-q)*D := by
  have hA : 0 ≤ 1-p-r := by linarith only [hpr]
  have hC : 0 ≤ p+r-q := by linarith only [hq',hr]
  have hZ : 0 < 1-p-r+q := by linarith only [hpr,hq]
  have hr' : 0 < 1-r := by linarith only [hpr,hp]
  have hH : 0 < p+r-p*r := by linarith only [hr,h,hq']
  have hX : 0 ≤ p-(1-r)*q := by linarith only [hq',mul_nonneg hr hq]
  have h1 : (p+r-p*r)*(p-q) ≤ p*(1-r)*(p+r-q) := by
    linarith only [mul_nonneg hr (sub_nonneg.mpr h)]
  have hu : (1-p-r)*r*(p-q) ≤ γ*(1-p-r+q)*(1-r)*(p+r-q) := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hr),
      mul_le_mul_of_nonneg_right hb (mul_nonneg hr'.le hC),
      mul_nonneg (mul_nonneg hg (sub_nonneg.mpr h)) (mul_nonneg hH.le (mul_nonneg hr'.le hC))]
  apply le_of_mul_le_mul_left _ (mul_pos hZ hr')
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hA hr) hr'.le),
    mul_le_mul_of_nonneg_left h6 (mul_nonneg hX hZ.le),
    mul_le_mul_of_nonneg_right hu hD]


/-- Below q = pr, try the mixture of rows 3 and 5 with row 6. -/
private theorem below₁ (p r q n s D γ : ℝ)
    (hp : 0 < p) (hr : 0 ≤ r) (hpr : p+r < 1)
    (hD : 0 ≤ D) (hg : 0 ≤ γ) (h : q ≤ p*r)
    (hb : (1-p-r)*(p*r) ≤ γ*(1-p-r+p*r)*(p+r-p*r))
    (hw : p*s + (1-p-r)*(1-p)*n ≤ D) (h6 : (1-r)*s ≤ D)
    (hm : r*p ≤ (p-(1-r)*q)*(1-p)) :
    (1-p-r)*r*n + (p-(1-r)*q)*s ≤ (1+γ)*(p+r-q)*D := by
  have hp' : 0 < 1-p := by linarith only [hpr,hr]
  have hr' : 0 < 1-r := by linarith only [hpr,hp]
  have hu : (1-p-r)*(p*r) ≤ γ*(1-p)*(1-r)*(p+r-q) := by
    linarith only [hb, mul_nonneg (mul_nonneg hg (mul_nonneg hp'.le hr'.le))
      (sub_nonneg.mpr h)]
  apply le_of_mul_le_mul_left _ (mul_pos hp' hr')
  linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hr hr'.le),
    mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_right hu hD]

/-- If the preceding mixture would use a negative coefficient,
compare instead to the boundary point (p,u) where q = p*u. -/
private theorem shifted (p r u γ : ℝ)
    (hp : 0 < p) (hu : 0 ≤ u) (hur : u ≤ r) (hpr : p+r < 1)
    (hg : 0 ≤ γ) (hb : (1-p-u)*(p*u) ≤ γ*(1-p-u+p*u)*(p+u-p*u)) :
    (1-p-r)*(p*u)*(p+p*r-p*u) ≤ γ*p*(1-p-r+p*u)*(p+r-p*u) := by
  have hpu := mul_nonneg hp.le hu
  have hZ : 0 ≤ 1-p-r+p*u := by linarith only [hpr,hpu]
  have hZ' : 0 < 1-p-u+p*u := by linarith only [hpr,hpu,hur]
  have hd : 0 ≤ 1+r-u := by linarith only [hur]
  have h1 : (1-p-r)*(1-p-u+p*u) ≤ (1-p-u)*(1-p-r+p*u) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hur) hpu]
  have h2 : (p+u-p*u)*(1+r-u) ≤ p+r-p*u := by
    linarith only [mul_nonneg (sub_nonneg.mpr hur) hZ'.le]
  have h3 : (1-p-r)*(p*u)*(1+r-u) ≤ γ*(1-p-r+p*u)*(p+r-p*u) := by
    apply le_of_mul_le_mul_left _ hZ'
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hpu hd),
      mul_le_mul_of_nonneg_right hb (mul_nonneg hZ hd),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hg (mul_nonneg hZ'.le hZ))]
  linarith only [mul_le_mul_of_nonneg_left h3 hp.le]

/-- Otherwise combine the mixture of rows 3 and 5 with row 2. -/
private theorem below₂ (p r q n s D γ : ℝ)
    (hp : 0 < p) (hr : 0 ≤ r) (hq : 0 ≤ q) (hq' : q < p) (hpr : p+r < 1)
    (hD : 0 ≤ D) (hg : 0 ≤ γ) (h : q ≤ p*r)
    (hb : ∀ u, 0 ≤ u → p+u ≤ 1 → (1-p-u)*(p*u) ≤ γ*(1-p-u+p*u)*(p+u-p*u))
    (hw : p*s + (1-p-r)*(1-p)*n ≤ D) (h2 : (1-p-r+q)*n ≤ D)
    (hm : (p-(1-r)*q)*(1-p) ≤ r*p) :
    (1-p-r)*r*n + (p-(1-r)*q)*s ≤ (1+γ)*(p+r-q)*D := by
  have hA : 0 ≤ 1-p-r := by linarith only [hpr]
  have hZ : 0 < 1-p-r+q := by linarith only [hpr,hq]
  have hX : 0 ≤ p-(1-r)*q := by linarith only [hq',mul_nonneg hr hq]
  have hu := div_nonneg hq hp.le
  have hur : q/p ≤ r := (div_le_iff₀ hp).2 (by linarith only [h])
  have hv := shifted p r (q/p) γ hp hu hur hpr hg
    (hb _ hu (by linarith only [hpr,hur]))
  rw [mul_div_cancel₀ q hp.ne'] at hv
  apply le_of_mul_le_mul_left _ (mul_pos hp hZ)
  linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hX hZ.le),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hA (sub_nonneg.mpr hm)),
    mul_le_mul_of_nonneg_right hv hD]


/-- Write v = a+c+1, p = (c+t)/v, r = (1-t)/v, q = c/v.
With n and s denoting scaled total and non-lowest mass, the mixture
p times row 5 plus (1-p) times row 3 dominates p*s + (1-p-r)*(1-p)*n.
Multiplying the objective by p+r-q puts it in the same coordinates. -/
private theorem second (a c t l i j e D ρ : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (he : 0 ≤ e) (hD : 0 ≤ D)
    (h2 : (l+i+j+e)*(a+c) ≤ D)
    (h3 : (l+i)*a + (j+e)*(a+c+t) ≤ D)
    (h5 : (i+e)*(a+c+1) + j*(c+t) ≤ D)
    (h6 : (i+j+e)*(a+c+t) ≤ D)
    (hρ : 0 < ρ) (hρ' : ρ < 1/2) (hre : ρ^3 - 3*ρ + 1 = 0) :
    l*(a*(1-t)) + (i+j+e)*(a+c+t) ≤ (1+ρ/(3-2*ρ))*D := by
  let v := a+c+1
  let p := (c+t)/v
  let r := (1-t)/v
  let q := c/v
  let n := (l+i+j+e)*v
  let s := (i+j+e)*v
  have hv : 0 < a+c+1 := by positivity
  have hp : 0 < p := div_pos (by positivity) hv
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht') hv.le
  have hq : 0 ≤ q := div_nonneg hc hv.le
  have hq' : q < p := (div_lt_div_iff_of_pos_right hv).mpr (by linarith only [ht])
  have hpr : p+r < 1 := by
    dsimp only [p,r,v]
    rw [← add_div, div_lt_iff₀ hv]
    linarith only [ha]
  have hp' : 0 ≤ 1-p := by linarith only [hpr,hr]
  have hC : 0 < p+r-q := by linarith only [hq',hr]
  have hg := (div_pos hρ (show 0 < 3-2*ρ by linarith only [hρ'])).le
  have hb (u : ℝ) (hu : 0 ≤ u) (hpu : p+u ≤ 1) := boundary ρ p u hρ hρ' hre hp hu hpu
  have hZ : (1-p-r+q)*n ≤ D := by
    apply le_trans _ h2
    apply le_of_eq
    dsimp only [p,r,q,n,v]
    field_simp
    ring
  have hS : (1-r)*s ≤ D := by
    apply le_trans _ h6
    apply le_of_eq
    dsimp only [r,s,v]
    field_simp
    ring
  have hw : p*s + (1-p-r)*(1-p)*n ≤ D := by
    have hw' : p*s + (1-p-r)*(1-p)*n + (1-p)*(c+t)*e =
        p*((i+e)*(a+c+1) + j*(c+t)) + (1-p)*((l+i)*a + (j+e)*(a+c+t)) := by
      dsimp only [p,r,s,n,v]
      field_simp
      ring
    linarith only [hw', mul_nonneg (mul_nonneg hp' (add_nonneg hc ht.le)) he,
      mul_le_mul_of_nonneg_left h5 hp.le, mul_le_mul_of_nonneg_left h3 hp']
  have bound : (1-p-r)*r*n + (p-(1-r)*q)*s ≤ (1+ρ/(3-2*ρ))*(p+r-q)*D := by
    rcases le_total (p*r) q with h|h
    · exact above p r q n s D _ hp hr hq hq' hpr hD hg h (hb r hr hpr.le) hZ hS
    rcases le_total (r*p) ((p-(1-r)*q)*(1-p)) with hm|hm
    · exact below₁ p r q n s D _ hp hr hpr hD hg h (hb r hr hpr.le) hw hS hm
    · exact below₂ p r q n s D _ hp hr hq hq' hpr hD hg h hb hw hZ hm
  have eq : (p+r-q)*(l*(a*(1-t)) + (i+j+e)*(a+c+t)) =
      (1-p-r)*r*n + (p-(1-r)*q)*s := by
    dsimp only [p,r,q,n,s,v]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hC
  rw [eq]
  linarith only [bound]

end Correlated

/-- For arbitrary correlated masses on a normalized rectangle, a common
upper bound on the six deterministic rows controls both lottery rows.
In fact rows 2, 3, 5 and 6 suffice. We keep the full set of hypotheses
to match the common economic interface. -/
theorem correlated_upper (a c t l i j e D : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (_hl : 0 ≤ l) (hi : 0 ≤ i) (hj : 0 ≤ j) (he : 0 ≤ e) (hD : 0 ≤ D)
    (_h1 : i*(a+1) + j*(c+t) + e*(a+c+1+t) ≤ D)
    (h2 : (l+i+j+e)*(a+c) ≤ D)
    (h3 : (l+i)*a + (j+e)*(a+c+t) ≤ D)
    (_h4 : (l+j)*c + (i+e)*(a+c+1) ≤ D)
    (h5 : (i+e)*(a+c+1) + j*(c+t) ≤ D)
    (h6 : (i+j+e)*(a+c+t) ≤ D)
    (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ < 1/2) (hre : ρ^3 - 3*ρ + 1 = 0) :
    (i+e)*(a+c+1) + j*(c+t+a*t) ≤ (1+ρ/(3-2*ρ))*D ∧
    l*(a*(1-t)) + (i+j+e)*(a+c+t) ≤ (1+ρ/(3-2*ρ))*D := by
  have hg : 1/8 ≤ ρ/(3-2*ρ) := by
    rw [le_div_iff₀ (show 0 < 3-2*ρ by linarith only [hr'])]
    linarith only [hre,pow_nonneg hr.le 3]
  have hsup := mul_le_mul_of_nonneg_right (add_le_add_right hg 1) hD
  constructor
  · exact (Correlated.first a c t i j e D ha hc ht ht' hi hj he hD h5 h6).trans hsup
  rcases ha.eq_or_lt with h|ha'
  · subst a
    apply le_trans _ hsup
    linarith only [h6,hD]
  exact Correlated.second a c t l i j e D ρ ha' hc ht ht' he hD h2 h3 h5 h6 hr hr' hre

end Sharp
