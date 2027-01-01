module
public import Support
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace Sharp
open Support Support.Binary

/-- Independence restricts weights only when requested. No positive-mass
assumption is needed for the universal statement. -/
def Fits (indep : Bool) (a c t : ℝ) (w : Four ℝ) : Prop :=
  valid a c t w ∧ (indep = true → w.l * w.e = w.i * w.j)

/-- The inequality concerns the two optimal revenues. The witness has
total probability one and strictly positive deterministic revenue. -/
def Tight (indep : Bool) (k : ℝ) : Prop :=
  (∀ a c t w, Fits indep a c t w →
    ∃ D R : ℝ, Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) R ∧ R ≤ k * D) ∧
  (∃ a c t w, Fits indep a c t w ∧ w.l + w.i + w.j + w.e = 1 ∧
    ∃ D : ℝ, 0 < D ∧ Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) (k * D))

/-- Economic comparison reduced to the two extra payment rows. -/
def RowBound (indep : Bool) (k : ℝ) : Prop :=
  ∀ (a c t l i j e D : ℝ),
    0 ≤ a → 0 ≤ c → 0 < t → t ≤ 1 → 0 ≤ l → 0 ≤ i → 0 ≤ j → 0 ≤ e → 0 ≤ D →
    i*(a+1) + j*(c+t) + e*(a+c+1+t) ≤ D →
    (l+i+j+e)*(a+c) ≤ D →
    (l+i)*a + (j+e)*(a+c+t) ≤ D →
    (l+j)*c + (i+e)*(a+c+1) ≤ D →
    (i+e)*(a+c+1) + j*(c+t) ≤ D →
    (i+j+e)*(a+c+t) ≤ D →
    (indep = true → l*e = i*j) →
    (i+e)*(a+c+1) + j*(c+t+a*t) ≤ k*D ∧
    l*(a*(1-t)) + (i+j+e)*(a+c+t) ≤ k*D

variable {indep : Bool} {k a c t D : ℝ} {w : Four ℝ}

private theorem bound_rows (hk : 1 ≤ k) (hu : RowBound indep k)
    (hf : Fits indep a c t w) (h : ∀ p ∈ det a c t, value w p ≤ D) :
    ∀ p ∈ mix a c t ++ det a c t, value w p ≤ k * D := by
  rcases hf with ⟨⟨ha,hc,ht,ht',hl,hi,hj,he⟩,hprod⟩
  simp only [det, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, value] at h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have hd : 0 ≤ D := by
    have hz := mul_nonneg (add_nonneg (add_nonneg (add_nonneg hl hi) hj) he) (add_nonneg ha hc)
    linarith only [h2,hz]
  have hdk := le_mul_of_one_le_left hd hk
  obtain ⟨h7,h8⟩ := hu a c t w.l w.i w.j w.e D ha hc ht ht' hl hi hj he hd
    (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3])
    (by linarith only [h4]) (by linarith only [h5]) (by linarith only [h6]) hprod
  simp only [List.forall_mem_append, mix, det, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, value]
  exact ⟨⟨by linarith only [h7], by linarith only [h8]⟩, h1.trans hdk, h2.trans hdk,
    h3.trans hdk, h4.trans hdk, h5.trans hdk, h6.trans hdk⟩

theorem universal (hk : 1 ≤ k) (hu : RowBound indep k) (hf : Fits indep a c t w) :
    ∃ D R : ℝ, Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) R ∧ R ≤ k * D := by
  obtain ⟨⟨p,_,hd,hp,hp'⟩,⟨q,hq,_,hr,hr'⟩⟩ := exact_binary _ _ _ _ hf.1
  exact ⟨value w p, value w q, ⟨hp,hp'⟩, ⟨hr,hr'⟩, bound_rows hk hu hf hd q hq⟩

/-- Sufficient conditions for attainment. Row two pays D. Row eight
pays kD. The remaining deterministic rows need only be bounded. -/
theorem equality_of_rows (hk : 1 ≤ k) (hu : RowBound indep k) (hf : Fits indep a c t w)
    (h1 : w.i*(a+1) + w.j*(c+t) + w.e*(a+c+1+t) ≤ D)
    (h2 : (w.l+w.i+w.j+w.e)*(a+c) = D)
    (h3 : (w.l+w.i)*a + (w.j+w.e)*(a+c+t) ≤ D)
    (h4 : (w.l+w.j)*c + (w.i+w.e)*(a+c+1) ≤ D)
    (h5 : (w.i+w.e)*(a+c+1) + w.j*(c+t) ≤ D)
    (h6 : (w.i+w.j+w.e)*(a+c+t) ≤ D)
    (h8 : w.l*(a*(1-t)) + (w.i+w.j+w.e)*(a+c+t) = k * D) :
    Optimum true (μ a c t w) D ∧ Optimum false (μ a c t w) (k * D) := by
  obtain ⟨⟨p,hp,hd,dp,dp'⟩,⟨q,hq,hr,rq,rq'⟩⟩ := exact_binary _ _ _ _ hf.1
  have hh : ∀ p ∈ det a c t, value w p ≤ D := by
    simp only [det, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, value]
    exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],
           by linarith only [h4],by linarith only [h5],by linarith only [h6]⟩
  have ed : value w p = D := by
    refine le_antisymm (hh p hp) ?_
    have hv := hd ⟨a+c,a+c,a+c,a+c⟩ (by simp [det])
    unfold value at hv ⊢
    linarith only [h2,hv]
  have er : value w q = k * D := by
    refine le_antisymm (bound_rows hk hu hf hh q hq) ?_
    have hv := hr ⟨a*(1-t),a+c+t,a+c+t,a+c+t⟩ (by simp [mix])
    unfold value at hv ⊢
    linarith only [h8,hv]
  rw [ed] at dp dp'
  rw [er] at rq rq'
  exact ⟨⟨dp,dp'⟩,⟨rq,rq'⟩⟩

end Sharp
