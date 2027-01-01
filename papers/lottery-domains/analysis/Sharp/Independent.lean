module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sharp bound on lottery gains under independence

This proof treats the rows in the paper as four-corner payment guarantees.
It uses the two high-value probabilities directly. The proof does not assume
positive mass at any corner. It divides by the first high-value probability
only after deriving its strict positivity from a positive lottery gain.
-/

@[expose] public section
namespace Sharp
namespace ProductBound

/-- Two useful ceilings for each lottery, one from separate pricing,
the other from the deterministic bundle in row 6. `F` and `H` are the
best single-good posted-price revenues at the two marginals. -/
private theorem ceilings (a c t x y F H D Δ : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hF : F = max a (x*(1+a)))
    (hc : c ≤ H) (hyw : y*(c+t) ≤ H) (hd : F+H ≤ D)
    (hb : (x + (1-x)*y)*(a+c+t) ≤ D)
    (hg : Δ+D = max (x*(a+c+1) + (1-x)*y*(c+t+a*t))
        ((1-x)*(1-y)*a*(1-t)+(x+(1-x)*y)*(a+c+t))) :
    Δ ≤ x*(c*(1-y)) ∧ Δ ≤ t*(a*(1-x))*y ∧ Δ ≤ t*x*y ∧
      (a*(1-x) ≤ x → Δ ≤ (1-t)*(x-a*(1-x)*y)) ∧
      (x ≤ a*(1-x) → Δ ≤ (1-t)*a*(1-x)*(1-y)) := by
  have sep : F + y*(c+t) ≤ D := by linarith only [hyw,hd]
  have cross : F + (1-x)*y*(c+t) + x*c ≤ D := by
    linarith only [hd, mul_le_mul_of_nonneg_left hyw (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left hc hx]
  have low (h : a*(1-x) ≤ x) :
      Δ+D = x*(a+c+1) + (1-x)*y*(c+t+a*t) := by
    exact hg.trans (max_eq_left (by
      linarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]))
  have high (h : x ≤ a*(1-x)) :
      Δ+D = (1-x)*(1-y)*a*(1-t)+(x+(1-x)*y)*(a+c+t) := by
    exact hg.trans (max_eq_right (by
      linarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]))
  suffices Δ ≤ x*(c*(1-y)) ∧ Δ ≤ t*(a*(1-x))*y ∧ Δ ≤ t*x*y from
    ⟨this.1,this.2.1,this.2.2,fun h => by linarith only [low h,hb],
      fun h => by linarith only [high h,hb]⟩
  rcases le_total (a*(1-x)) x with h | h
  · rw [hF, max_eq_right (by linarith only [h] : a ≤ x*(1+a))] at sep cross
    have slack := mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr h)) hy
    exact ⟨by linarith only [sep,low h,slack],by linarith only [cross,low h],
      by linarith only [cross,low h,slack]⟩
  · rw [hF, max_eq_left (by linarith only [h] : x*(1+a) ≤ a)] at sep cross
    have slack := mul_nonneg ht.le (sub_nonneg.mpr h)
    have remainder := mul_nonneg slack (sub_nonneg.mpr hy')
    exact ⟨by linarith only [sep,high h,remainder],by linarith only [cross,high h,slack],
      by linarith only [cross,high h,remainder]⟩

/-- A positive gain Δ defines s² = Δ/(tx). The two price regimes for
good one give two different square remainders, both nonnegative. -/
private theorem bound_deterministic (a c t x y F H D s : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (hx : 0 < x)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hF : F = max a (x*(1+a))) (hyw : y*(c+t) ≤ H) (hd : F+H ≤ D)
    (hb : t*s^2 ≤ c*(1-y)) (ha' : x*s^2 ≤ a*(1-x)*y) (hsy : s^2 ≤ y)
    (hlo : a*(1-x) ≤ x → t*x*s^2 ≤ (1-t)*(x-a*(1-x)*y))
    (hhi : x ≤ a*(1-x) → t*x*s^2 ≤ (1-t)*a*(1-x)*(1-y)) :
    t*x*(1+s)^2 ≤ (1-s^2)*D := by
  have h1s : 0 ≤ 1-s^2 := sub_nonneg.mpr (hsy.trans hy')
  have h1t : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have small : t ≤ (1-s^2)*(c+t) := by
    linarith only [hb, mul_le_mul_of_nonneg_left hsy hc]
  have second : t*y ≤ (1-s^2)*H := by
    linarith only [mul_le_mul_of_nonneg_left small hy,
      mul_le_mul_of_nonneg_left hyw h1s]
  have combine : (1-s^2)*F + t*y ≤ (1-s^2)*D := by
    linarith only [second,mul_le_mul_of_nonneg_left hd h1s]
  rcases le_total (a*(1-x)) x with low | high
  · have f : F = x*(1+a) := hF.trans (max_eq_right (by linarith only [low]))
    have fx : t*x ≤ x - x*s^2 := by
      linarith only [hlo low, mul_le_mul_of_nonneg_left ha' h1t]
    have first : t*x*(1+a) ≤ (1-s^2)*F := by
      rw [f]; linarith only [mul_le_mul_of_nonneg_right fx (by positivity : 0 ≤ 1+a)]
    have mass : (1+a)*x*s^2 ≤ a*y := by
      have hmul : (1+a)*a*(1-x) ≤ a := by
        linarith only [mul_le_mul_of_nonneg_left low ha.le]
      linarith only [mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 1+a),
        mul_le_mul_of_nonneg_right hmul hy]
    have sq : x*(1+s)^2 ≤ x*(1+a)+y := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [mass,mul_nonneg hx.le (sq_nonneg (a-s))]
    linarith only [combine,first,mul_le_mul_of_nonneg_left sq ht.le]
  · have f : F = a := hF.trans (max_eq_left (by linarith only [high]))
    have xp : 0 < 1-x := by
      by_contra! h
      linarith only [mul_nonpos_of_nonneg_of_nonpos ha.le h,high,hx]
    have first : t*x ≤ (1-x)*(1-s^2)*F := by
      rw [f]
      have weak := mul_le_mul_of_nonneg_left (sub_le_sub_left hsy 1)
        (mul_nonneg (mul_nonneg h1t ha.le) xp.le)
      linarith only [hhi high,weak,
        mul_le_mul_of_nonneg_left high (mul_nonneg ht.le h1s)]
    have sq : (1-x)*x*(1+s)^2 ≤ x+(1-x)*y := by
      linarith only [mul_le_mul_of_nonneg_left hsy xp.le,sq_nonneg (x-(1-x)*s)]
    apply le_of_mul_le_mul_left _ xp
    linarith only [first,mul_le_mul_of_nonneg_left sq ht.le,
      mul_le_mul_of_nonneg_left combine xp.le]

/-- The one-variable sharp constant, with an exact square remainder. -/
private theorem golden (s q : ℝ) (hs : 0 ≤ s) (hq : 0 < q)
    (hqe : q^2 + q = 1) :
    s^2*(1-s^2) ≤ q^5*(1+s)^2 := by
  have hq' : 1 ≤ 2*q := by
    by_contra! h
    nlinarith only [hq,h,hqe]
  have h5 : q^5 = 5*q-3 := by
    linarith only [hqe, congrArg (fun z : ℝ => z*q) hqe,
      congrArg (fun z : ℝ => z*q^2) hqe, congrArg (fun z : ℝ => z*q^3) hqe]
  have eq : q^5*(1+s)-s^2*(1-s) = (s-q)^2*(s+2*q-1) := by
    rw [h5]
    linarith only [hqe,congrArg (fun z : ℝ => z*q) hqe,
      congrArg (fun z : ℝ => z*s) hqe]
  have ineq := mul_nonneg (sq_nonneg (s-q)) (by linarith only [hq',hs] : 0 ≤ s+2*q-1)
  rw [← eq] at ineq
  linarith only [mul_nonneg ineq (by positivity : 0 ≤ 1+s)]

/-- Marginal probabilities x and y are in the closed interval [0,1]. -/
private theorem normalized (a c t x y D : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hD : 0 ≤ D)
    (h1 : x*(1+a)+y*(c+t) ≤ D)
    (h2 : a+c ≤ D)
    (h3 : a+y*(c+t) ≤ D)
    (h4 : x*(1+a)+c ≤ D)
    (h6 : (x + (1-x)*y)*(a+c+t) ≤ D)
    (q : ℝ) (hq : 0 < q) (hqe : q^2 + q = 1) :
    max (x*(a+c+1) + (1-x)*y*(c+t+a*t))
        ((1-x)*(1-y)*a*(1-t)+(x+(1-x)*y)*(a+c+t)) ≤ (1+q^5)*D := by
  let F := max a (x*(1+a))
  let H := max c (y*(c+t))
  have sep : F + H ≤ D := by
    dsimp [F,H]
    rw [← max_add_add_right]
    exact max_le (by rw [← max_add_add_left]; exact max_le h2 h3)
      (by rw [← max_add_add_left]; exact max_le h4 h1)
  let R := max (x*(a+c+1) + (1-x)*y*(c+t+a*t))
    ((1-x)*(1-y)*a*(1-t)+(x+(1-x)*y)*(a+c+t))
  let Δ := R-D
  change R ≤ _
  by_cases weak : Δ ≤ 0
  · dsimp only [Δ] at weak
    linarith only [weak,mul_nonneg (pow_nonneg hq.le 5) hD]
  have pos : 0 < Δ := lt_of_not_ge weak
  obtain ⟨c1,c2,c3,c4,c5⟩ :=
    ceilings a c t x y F H D Δ ht ht' hx hx' hy hy' rfl
      (le_max_left ..) (le_max_right ..) sep h6 (sub_add_cancel R D)
  have xp : 0 < x := hx.lt_of_ne (by
    intro h
    rw [← h] at c3
    linarith only [c3,pos])
  have ap : 0 < a := ha.lt_of_ne (by
    intro h
    rw [← h] at c2
    linarith only [c2,pos])
  let s := Real.sqrt (Δ/(t*x))
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have def_s : t*x*s^2 = Δ := by
    dsimp only [s]
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have b1 : t*s^2 ≤ c*(1-y) := by
    apply le_of_mul_le_mul_left _ xp
    linarith only [c1,def_s]
  have b2 : x*s^2 ≤ a*(1-x)*y := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [c2,def_s]
  have b3 : s^2 ≤ y := by
    apply le_of_mul_le_mul_left _ (mul_pos ht xp)
    linarith only [c3,def_s]
  have hgap : 0 < 1-s^2 := by
    by_contra! h
    have hy1 : y = 1 := by linarith only [h,b3,hy']
    rw [hy1] at b1
    linarith only [b1,ht,mul_nonpos_of_nonneg_of_nonpos ht.le h]
  rw [← def_s] at c4 c5
  have bound := bound_deterministic a c t x y F H D s ap hc ht ht' xp hy hy'
    rfl (le_max_right ..) sep b1 b2 b3 c4 c5
  have gt := mul_le_mul_of_nonneg_left (golden s q sp hq hqe) (mul_pos ht xp).le
  have gq := mul_le_mul_of_nonneg_left bound (pow_nonneg hq.le 5)
  have small : Δ ≤ q^5*D := by
    apply le_of_mul_le_mul_left _ hgap
    rw [← def_s]
    linarith only [gt,gq]
  dsimp only [Δ] at small
  linarith only [small]

end ProductBound

/-- For any independent four-corner law, allow both extra lottery rows.
The asserted bound holds for any common upper bound D for the deterministic
rows. In fact rows 1–4 and 6 suffice for this comparison. -/
theorem independent_lottery_upper (a c t l i j e D : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hi : 0 ≤ i) (hj : 0 ≤ j) (he : 0 ≤ e) (hD : 0 ≤ D)
    (h1 : i*(a+1) + j*(c+t) + e*(a+c+1+t) ≤ D)
    (h2 : (l+i+j+e)*(a+c) ≤ D)
    (h3 : (l+i)*a + (j+e)*(a+c+t) ≤ D)
    (h4 : (l+j)*c + (i+e)*(a+c+1) ≤ D)
    (h6 : (i+j+e)*(a+c+t) ≤ D)
    (hind : l*e = i*j) (q : ℝ) (hq : 0 < q) (hqe : q^2 + q = 1) :
    (i+e)*(a+c+1) + j*(c+t+a*t) ≤ (1+q^5)*D ∧
    l*(a*(1-t)) + (i+j+e)*(a+c+t) ≤ (1+q^5)*D := by
  let M := l+i+j+e
  by_cases hm : M = 0
  · dsimp only [M] at hm
    have l0 : l = 0 := by linarith only [hm,hl,hi,hj,he]
    have i0 : i = 0 := by linarith only [hm,hl,hi,hj,he]
    have j0 : j = 0 := by linarith only [hm,hl,hi,hj,he]
    have e0 : e = 0 := by linarith only [hm,hl,hi,hj,he]
    simp only [l0,i0,j0,e0,zero_add,zero_mul]
    exact ⟨by positivity,by positivity⟩
  have mp : 0 < M := lt_of_le_of_ne (by dsimp [M]; positivity) (Ne.symm hm)
  let x := (i+e)/M
  let y := (j+e)/M
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hx' : x ≤ 1 := by
    apply (div_le_iff₀ mp).mpr
    dsimp only [M]; linarith only [hl,hj]
  have hy' : y ≤ 1 := by
    apply (div_le_iff₀ mp).mpr
    dsimp only [M]; linarith only [hl,hi]
  have mx : M*x = i+e := mul_div_cancel₀ _ mp.ne'
  have my : M*y = j+e := mul_div_cancel₀ _ mp.ne'
  have mass : M = l+i+j+e := rfl
  have mj : M*((1-x)*y) = j := by
    apply mul_left_cancel₀ mp.ne'
    calc
      M * (M*((1-x)*y)) = (M - M*x)*(M*y) := by ring
      _ = M*j := by rw [mx,my,mass]; linarith only [hind]
  have ml : M*((1-x)*(1-y)) = l := by linarith only [mass,mx,mj]
  have mh : M*(x+(1-x)*y) = i+j+e := by linarith only [mx,mj]
  have d1 : x*(1+a)+y*(c+t) ≤ D/M := by
    apply (le_div_iff₀' mp).mpr
    rw [mul_add,← mul_assoc,mx,← mul_assoc,my]
    linarith only [h1]
  have d2 : a+c ≤ D/M := (le_div_iff₀' mp).mpr h2
  have d3 : a + y*(c+t) ≤ D/M := by
    apply (le_div_iff₀' mp).mpr
    rw [mul_add,← mul_assoc,my,mass]
    linarith only [h3]
  have d4 : x*(1+a) + c ≤ D/M := by
    apply (le_div_iff₀' mp).mpr
    rw [mul_add,← mul_assoc,mx,mass]
    linarith only [h4]
  have d6 : (x+(1-x)*y)*(a+c+t) ≤ D/M := by
    apply (le_div_iff₀' mp).mpr
    rw [← mul_assoc,mh]
    exact h6
  have bound := ProductBound.normalized a c t x y (D/M) ha hc ht ht' hx hx' hy hy'
    (by positivity) d1 d2 d3 d4 d6 q hq hqe
  rw [← mul_div_assoc (1+q^5) D M, max_le_iff,le_div_iff₀' mp,le_div_iff₀' mp] at bound
  constructor
  · have first := bound.1
    rw [mul_add,← mul_assoc,mx,← mul_assoc,mj] at first
    exact first
  · have second := bound.2
    rw [mul_add,mul_assoc _ a (1-t),← mul_assoc M,ml,← mul_assoc M,mh] at second
    exact second

/-- The six-row interface shared with the correlated bound. -/
theorem independent_upper (a c t l i j e D : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hi : 0 ≤ i) (hj : 0 ≤ j) (he : 0 ≤ e) (hD : 0 ≤ D)
    (h1 : i*(a+1) + j*(c+t) + e*(a+c+1+t) ≤ D)
    (h2 : (l+i+j+e)*(a+c) ≤ D)
    (h3 : (l+i)*a + (j+e)*(a+c+t) ≤ D)
    (h4 : (l+j)*c + (i+e)*(a+c+1) ≤ D)
    (_h5 : (i+e)*(a+c+1) + j*(c+t) ≤ D)
    (h6 : (i+j+e)*(a+c+t) ≤ D)
    (hind : l*e = i*j) (q : ℝ) (hq : 0 < q) (hqe : q^2 + q = 1) :
    (i+e)*(a+c+1) + j*(c+t+a*t) ≤ (1+q^5)*D ∧
    l*(a*(1-t)) + (i+j+e)*(a+c+t) ≤ (1+q^5)*D := by
  exact independent_lottery_upper a c t l i j e D ha hc ht ht' hl hi hj he hD
    h1 h2 h3 h4 h6 hind q hq hqe

end Sharp
