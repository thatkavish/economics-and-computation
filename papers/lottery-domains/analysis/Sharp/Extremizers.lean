module
public import Sharp.Model

/-!
# Two attaining distributions

All displayed low values are in units of the larger gap.
-/
@[expose] public section
noncomputable section
namespace Sharp
open Support Support.Binary

theorem product_witness (q : ℝ) (hq : 0 < q) (hqe : q^2+q = 1)
    (hu : RowBound true (1+q^5)) :
    let w : Four ℝ := ⟨q^2,q^3,q^3,q^4⟩
    Fits true q (q^2) q w ∧ w.l + w.i + w.j + w.e = 1 ∧
    Optimum true (μ q (q^2) q w) 1 ∧ Optimum false (μ q (q^2) q w) ((1+q^5)*1) := by
  have hq1 : q ≤ 1 := by nlinarith
  have e1 := congrArg (fun x : ℝ => q*x) hqe
  have e2 := congrArg (fun x : ℝ => q^2*x) hqe
  have e3 := congrArg (fun x : ℝ => q^3*x) hqe
  have e4 := congrArg (fun x : ℝ => q^4*x) hqe
  have good : Fits true q (q^2) q ⟨q^2,q^3,q^3,q^4⟩ :=
    ⟨⟨hq.le,by positivity,hq,hq1,by positivity,by positivity,by positivity,by positivity⟩,
     fun _ => by dsimp; ring⟩
  refine ⟨good,by dsimp; linarith only [hqe,e1,e2],?_⟩
  apply equality_of_rows (by simp; positivity) hu good <;>
    dsimp <;> linarith only [hqe,e1,e2,e3,e4]

theorem correlated_witness (p : ℝ) (hp : 0 < p) (hp' : p < 1/2)
    (hpe : p^3-3*p+1 = 0) (hu : RowBound false (1+p/(3-2*p))) :
    let w : Four ℝ := ⟨p,1-2*p,p,0⟩
    let a := (1-2*p)/(p*(2-p))
    let c := p/(2-p)
    let t := (1-p)/(2-p)
    let D := (1-p)^2/(p*(2-p))
    Fits false a c t w ∧ w.l + w.i + w.j + w.e = 1 ∧ 0 < D ∧
    Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) ((1+p/(3-2*p))*D) := by
  intro w a c t D
  have h1 : 0 < 1-2*p := by linarith
  have h2 : 0 < 2-p := by linarith
  have h3 : 0 < 3-2*p := by linarith
  have h4 : 0 < 1-p := by linarith
  have hct : c ≤ t := (div_le_div_iff_of_pos_right h2).mpr (by linarith)
  have hc : 0 < c := div_pos hp h2
  have good : Fits false a c t w :=
    ⟨⟨by unfold a; positivity,hc.le,div_pos h4 h2,(div_le_iff₀ h2).mpr (by linarith),
      hp.le,h1.le,hp.le,le_rfl⟩,by simp⟩
  have r5 : (1-2*p)*(a+c+1) + p*(c+t) = D := by unfold a c t D; field_simp; ring
  have r6 : (1-2*p+p)*(a+c+t) = D := by unfold a c t D; field_simp; ring
  refine ⟨good, by dsimp [w]; ring, by unfold D; positivity, ?_⟩
  apply equality_of_rows (by simp; positivity) hu good
  · dsimp [w]
    linarith only [r5, mul_pos h1 hc]
  · dsimp [w,a,c,D]
    field_simp
    ring
  · dsimp [w,a,c,t,D]
    apply le_of_eq
    field_simp
    ring
  · dsimp [w]
    linarith only [r5, mul_le_mul_of_nonneg_left hct hp.le]
  · dsimp [w]
    linarith only [r5]
  · dsimp [w]
    linarith only [r6]
  · have eq : p*(a*(1-t)) = p/(3-2*p)*D := by
      unfold a t D
      field_simp
      rw [eq_div_iff (show (3-p*2) ≠ 0 by linarith)]
      linarith only [hpe]
    dsimp [w]
    linarith only [eq,r6]

end Sharp
