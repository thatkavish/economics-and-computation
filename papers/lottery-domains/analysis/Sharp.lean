module
public import Sharp.Correlated
public import Sharp.Independent
public import Sharp.Simple
public import Sharp.Extremizers

/-!
# Sharp optimal-revenue comparisons for binary values

Both constants are specified algebraically and enclosed by rational bounds.
The theorems include existence of real roots, optimal rules for each prior,
and an attaining probability law with positive benchmark revenue.
-/
@[expose] public section
noncomputable section
namespace Sharp

theorem sharp_correlated :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ ρ^3-3*ρ+1 = 0 ∧
      1.150644251426 < 1+ρ/(3-2*ρ) ∧ 1+ρ/(3-2*ρ) < 1.150644251427 ∧
      Tight false (1+ρ/(3-2*ρ)) := by
  have cont : Continuous (fun p : ℝ => p^3-3*p+1) := by fun_prop
  obtain ⟨p, h, eq⟩ := intermediate_value_Icc'
    (show (0.347296355333860:ℝ) ≤ 0.347296355333861 by norm_num)
    cont.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  have hp : 0 < p := by linarith [h.1]
  have hp' : p < 1/2 := by linarith [h.2]
  have hd : 0 < 3-2*p := by linarith
  have hk : 1 ≤ 1+p/(3-2*p) := by simp; positivity
  have hu : RowBound false (1+p/(3-2*p)) := by
    intro a c t l i j e D ha hc ht ht' hl hi hj he hD h1 h2 h3 h4 h5 h6 _
    exact correlated_upper a c t l i j e D ha hc ht ht' hl hi hj he hD h1 h2 h3 h4 h5 h6 p hp hp' eq
  refine ⟨p,hp,hp',eq,?_,?_,(fun _ _ _ _ => universal hk hu),?_⟩
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hd]
    linarith [h.1]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hd]
    linarith [h.2]
  · obtain ⟨good, mass, d, opt⟩ := correlated_witness p hp hp' eq hu
    exact ⟨_,_,_,_,good,mass,_,d,opt⟩

theorem sharp_independent :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q^2+q = 1 ∧
      1.090169943749 < 1+q^5 ∧ 1+q^5 < 1.090169943750 ∧
      Tight true (1+q^5) := by
  have cont : Continuous (fun q : ℝ => q^2+q) := by fun_prop
  obtain ⟨q, h, eq⟩ := intermediate_value_Icc
    (show (0.618033988749894:ℝ) ≤ 0.618033988749895 by norm_num)
    cont.continuousOn (show 1 ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  have hq : 0 < q := by linarith [h.1]
  have hq' : q < 1 := by linarith [h.2]
  have hk : 1 ≤ 1+q^5 := by simp; positivity
  have hu : RowBound true (1+q^5) := by
    intro a c t l i j e D ha hc ht ht' hl hi hj he hD h1 h2 h3 h4 h5 h6 hind
    exact independent_upper a c t l i j e D ha hc ht ht' hl hi hj he hD h1 h2 h3 h4 h5 h6
      (hind rfl) q hq eq
  refine ⟨q,hq,hq',eq,?_,?_,(fun _ _ _ _ => universal hk hu),?_⟩
  · linarith only [pow_le_pow_left₀ (by norm_num) h.1 5]
  · linarith only [pow_le_pow_left₀ hq.le h.2 5]
  · obtain ⟨good, mass, opt⟩ := product_witness q hq eq hu
    exact ⟨_,_,_,_,good,mass,1,one_pos,opt⟩

end Sharp
