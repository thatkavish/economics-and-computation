module
public import Support.Menu

/-!
# Strict gaps on bad common supports

Two crossing types suffice for three positive levels or an upper level
greater than twice the lower one. Below that ratio the obstruction uses
three types. The inequalities hold over any linearly ordered field.
-/
@[expose] public section
namespace Support
open Lean Grind Std OrderedRing

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K]

private theorem fraction {y x : K} (hy : 0 < y) (hxy : y < x) :
    ∃ r : K, 0 < r ∧ r < 1 ∧ x * r = y := by
  have hx : 0 < x := by grind
  refine ⟨y/x, ?_, ?_, ?_⟩
  · rw [Field.div_eq_mul_inv]
    exact mul_pos hy (Field.IsOrdered.inv_pos_iff.mpr hx)
  · rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ hx]
    grind
  · grind

/-- IR bounds payment by total value. -/
private theorem cap {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {o : Offer K} (box : feasible o) (ir : 0 ≤ util (a,b) o) :
    o.p ≤ a+b := by
  have := mul_le_mul_of_nonneg_left box.2.1 ha
  have := mul_le_mul_of_nonneg_left box.2.2.2 hb
  simp only [util] at ir
  grind

/-- If w can imitate v and v receives the pair, w cannot pay more. -/
private theorem pair_cap {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {o t : Offer K} (box : feasible o) (ic : util (a,b) t ≤ util (a,b) o)
    (hx : t.x = 1) (hy : t.y = 1) : o.p ≤ t.p := by
  have := mul_le_mul_of_nonneg_left box.2.1 ha
  have := mul_le_mul_of_nonneg_left box.2.2.2 hb
  simp only [util, hx, hy] at ic
  grind

private theorem cross_bound {a b c d r : K} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 ≤ d) (hgap : b-d < c-a) (hr : 0 < r) (heq : (c-a)*r = b-d)
    {v w : Offer K} (bv : feasible v) (bw : feasible w)
    (iv : 0 ≤ util (a,b) v) (iw : 0 ≤ util (c,d) w)
    (ic : util (c,d) v ≤ util (c,d) w) (det : pureOffer v)
    (hdb : d < b) :
    (c-a)*v.p + (2*a)*w.p < (c-a)*(b+a*r) + (2*a)*(c+d) := by
  have hx : 0 < c-a := by grind
  have hp : 0 < 2*a := by grind
  by_cases hv : v.x = 1 ∧ v.y = 1
  · have hvp := cap (by grind : 0 ≤ a) (by grind : 0 ≤ b) bv iv
    have hwp := pair_cap (by grind : 0 ≤ c) hd bw ic hv.1 hv.2
    have h₁ := mul_le_mul_of_nonneg_left hvp (Std.le_of_lt hx)
    have h₂ := mul_le_mul_of_nonneg_left (show w.p ≤ a+b by grind) (Std.le_of_lt hp)
    have h₃ := mul_pos ha (show 0 < (c-a)-(b-d) by grind)
    have h₄ := congrArg (a * ·) heq
    grind
  · have hvp : v.p ≤ b := by
      simp only [util] at iv
      rcases det with ⟨x|x, y|y⟩ <;> rw [x, y] at iv <;> grind
    have hwp := cap (by grind : 0 ≤ c) hd bw iw
    have h₁ := mul_le_mul_of_nonneg_left hvp (Std.le_of_lt hx)
    have h₂ := mul_le_mul_of_nonneg_left hwp (Std.le_of_lt hp)
    have h₃ := mul_pos hx (mul_pos ha hr)
    grind

/-- Split on the middle type only. Receipt of item two already forces
the last payment down to at most 2a, whether or not item one is included. -/
private theorem triple_bound {a b r : K} (ha : 0 < a) (hab : a < b) (hb : b < 2*a)
    (heq : a*r = b-a) {u v w : Offer K} (bu : feasible u) (bv : feasible v)
    (bw : feasible w) (iu : 0 ≤ util (b,0) u) (iv : 0 ≤ util (a,a) v)
    (iw : 0 ≤ util (a,b) w) (ic₁ : util (b,0) v ≤ util (b,0) u)
    (ic₂ : util (a,b) v ≤ util (a,b) w) (det : pureOffer v) :
    a*u.p + (b-a)*v.p + (2*a)*w.p < a*b + (b-a)*b + (2*a)*(a+b-(b-a)*r) := by
  have up : u.p ≤ b := by
    have := cap (by grind : 0 ≤ b) (by grind : (0:K) ≤ 0) bu iu
    grind
  have vp := cap (by grind : 0 ≤ a) (by grind : 0 ≤ a) bv iv
  have wp := cap (by grind : 0 ≤ a) (by grind : 0 ≤ b) bw iw
  have upper : a*u.p + (b-a)*v.p + (2*a)*w.p ≤ a*b + (2*a)*(a+b) := by
    have hx := mul_le_mul_of_nonneg_left bu.2.1 (by grind : 0 ≤ b)
    have hw := mul_le_mul_of_nonneg_left bw.2.1 (by grind : 0 ≤ a)
    have hy := mul_le_mul_of_nonneg_left bw.2.2.2 (by grind : 0 ≤ b)
    simp only [util] at iv ic₁ ic₂
    have h₁ := mul_le_mul_of_nonneg_left up (by grind : 0 ≤ a)
    have h₂ := mul_le_mul_of_nonneg_left wp (by grind : 0 ≤ 2*a)
    rcases det.2 with ty | ty
    · rw [ty] at iv
      rcases det.1 with tx | tx
      · rw [tx] at iv
        have h₃ := mul_le_mul_of_nonneg_left (show v.p ≤ 0 by grind) (by grind : 0 ≤ b-a)
        grind
      · rw [tx] at iv ic₁
        have h₃ := mul_le_mul_of_nonneg_left (show v.p ≤ a by grind) (by grind : 0 ≤ b-a)
        have h₄ := mul_le_mul_of_nonneg_left (show u.p ≤ a by grind) (by grind : 0 ≤ a)
        grind
    · rw [ty] at iv ic₂
      have h₃ := mul_le_mul_of_nonneg_left vp (by grind : 0 ≤ b-a)
      have h₄ := mul_le_mul_of_nonneg_left (show w.p ≤ 2*a by grind) (by grind : 0 ≤ 2*a)
      grind
  have hgain := mul_pos (show 0 < b-a by grind) (show 0 < 2*a-b by grind)
  have := congrArg ((b-a) * ·) heq
  grind

/-- A crossing with positive value on the lottery coordinate and unequal
gaps. Weights are cleared of denominators. -/
theorem crossing_gap (S : K → Prop) {a b c d : K}
    (sa : S a) (sb : S b) (sc : S c) (sd : S d)
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hdb : d < b)
    (hgap : b-d < c-a) : Gap S := by
  obtain ⟨r, hr, hru, heq⟩ := fraction (show 0 < b-d by grind) hgap
  let v : Val K := (a,b)
  let w : Val K := (c,d)
  let μ : Law K := [(v,c-a), (w,2*a)]
  let q : Offer K := ⟨r,1,b+a*r⟩
  let t : Offer K := ⟨1,1,c+d⟩
  let os := [q,t]
  have h₁ : 0 < c-a := by grind
  have h₂ : 0 < 2*a := by grind
  have hv : active μ v := ⟨c-a, by simp [μ], h₁⟩
  have hw : active μ w := ⟨2*a, by simp [μ], h₂⟩
  have hf : ∀ o ∈ os, feasible o := by
    simp [os, feasible, q, t]
    grind
  have hq := sell_bound os v q (by simp [os])
    (by simp [v, q, util]; grind)
    (by simp [v, os, q, t, util]; grind)
  have ht := sell_bound os w t (by simp [os])
    (by simp [w, t, util]; grind)
    (by simp [w, os, q, t, util]; grind)
  refine ⟨μ, ?_, by simp [μ], sell os, sell_truth os hf, sell_ties os, ?_⟩
  · simp [OnSquare, μ, v, w, sa, sb, sc, sd]
    grind
  intro m hm det
  have upper := cross_bound ha hab hd hgap hr heq (hm.box v hv) (hm.box w hw)
    (hm.ir v hv) (hm.ir w hw) (hm.ic w hw v hv) (det v hv) hdb
  have lower₁ := mul_le_mul_of_nonneg_left hq (Std.le_of_lt h₁)
  have lower₂ := mul_le_mul_of_nonneg_left ht (Std.le_of_lt h₂)
  dsimp only [q, t] at lower₁ lower₂
  simp only [revenue, μ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- A narrow upper gap. Types (b,0) and (a,a) can share the first
option, and (a,b) can select the pair. The gain over the deterministic
upper bound is (b-a)(2a-b) in these weights. -/
theorem narrow_gap (S : K → Prop) {a b : K}
    (s₀ : S 0) (sa : S a) (sb : S b)
    (ha : 0 < a) (hab : a < b) (hb : b < 2*a) : Gap S := by
  have hg : 0 < b-a := by grind
  have hp : 0 < 2*a := by grind
  obtain ⟨r, hr, hru, heq⟩ := fraction hg (show b-a < a by grind)
  let u : Val K := (b,0)
  let v : Val K := (a,a)
  let w : Val K := (a,b)
  let μ : Law K := [(u,a), (v,b-a), (w,2*a)]
  let q : Offer K := ⟨1,r,b⟩
  let t : Offer K := ⟨1,1,a+b-(b-a)*r⟩
  let os := [q,t]
  have hu : active μ u := ⟨a, by simp [μ], ha⟩
  have hv : active μ v := ⟨b-a, by simp [μ], hg⟩
  have hw : active μ w := ⟨2*a, by simp [μ], hp⟩
  have hf : ∀ o ∈ os, feasible o := by
    simp [os, feasible, q, t]
    grind
  have hr₁ := mul_pos hg hr
  have hr₂ := mul_lt_mul_of_pos_left hru hg
  have huq := sell_bound os u q (by simp [os])
    (by simp [u, q, util]; grind)
    (by simp [u, os, q, t, util]; grind)
  have hvq := sell_bound os v q (by simp [os])
    (by simp [v, q, util]; grind)
    (by simp [v, os, q, t, util]; grind)
  have hwt := sell_bound os w t (by simp [os])
    (by simp [w, t, util]; grind)
    (by simp [w, os, q, t, util]; grind)
  refine ⟨μ, ?_, by simp [μ], sell os, sell_truth os hf, sell_ties os, ?_⟩
  · simp [OnSquare, μ, u, v, w, s₀, sa, sb]
    grind
  intro m hm det
  have upper := triple_bound ha hab hb heq (hm.box u hu) (hm.box v hv) (hm.box w hw)
    (hm.ir u hu) (hm.ir v hv) (hm.ir w hw) (hm.ic u hu v hv) (hm.ic w hw v hv) (det v hv)
  have lower₁ := mul_le_mul_of_nonneg_left huq (Std.le_of_lt ha)
  have lower₂ := mul_le_mul_of_nonneg_left hvq (Std.le_of_lt hg)
  have lower₃ := mul_le_mul_of_nonneg_left hwt (Std.le_of_lt hp)
  dsimp only [q, t] at lower₁ lower₂ lower₃
  simp only [revenue, μ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem outside {S : K → Prop} (hn : ¬Good S) (l h : K) :
    ∃ x, S x ∧ x ≠ l ∧ x ≠ h := by
  apply Classical.byContradiction
  intro hex
  apply hn
  left
  refine ⟨l,h,fun x hx => ?_⟩
  by_cases he : x = l
  · exact Or.inl he
  right
  exact Classical.byContradiction fun hh => hex ⟨x,hx,he,hh⟩

private theorem positives {S : K → Prop} (hs : ∀ x, S x → 0 ≤ x) (hn : ¬Good S) :
    ∃ a b, S a ∧ S b ∧ 0 < a ∧ a < b := by
  obtain ⟨x, sx, hx, _⟩ := outside hn 0 0
  obtain ⟨y, sy, hy, hyx⟩ := outside hn 0 x
  have := hs x sx
  have := hs y sy
  by_cases he : x < y
  · exact ⟨x,y,sx,sy,by grind,he⟩
  exact ⟨y,x,sy,sx,by grind,by grind⟩

private theorem third_positive {S : K → Prop} (hs : ∀ x, S x → 0 ≤ x) (hn : ¬Good S)
    (a b : K) (ha : 0 < a) (h : S 0 → b = 2*a) :
    ∃ c, S c ∧ 0 < c ∧ c ≠ a ∧ c ≠ b := by
  by_cases hz : S 0
  · apply Classical.byContradiction
    intro hex
    apply hn
    right
    refine ⟨a, ha, fun x hx => ?_⟩
    have := hs x hx
    have := h hz
    apply Classical.byContradiction
    intro hno
    exact hex ⟨x,hx,by grind,by grind,by grind⟩
  obtain ⟨c, sc, ca, cb⟩ := outside hn a b
  have := hs c sc
  exact ⟨c,sc,by grind,ca,cb⟩

/-- Any three distinct positive levels admit a two-type counterexample. -/
theorem positive_triple_gap (S : K → Prop) {a b c : K}
    (sa : S a) (sb : S b) (sc : S c) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) : Gap S :=
  crossing_gap S sa sb sc sa ha (by grind) (by grind) hab (by grind)

/-- The necessity half, with a globally truthful strict witness on at
most three positive atoms and no compactness or finiteness assumption. -/
theorem negative (S : K → Prop) (hs : ∀ x, S x → 0 ≤ x) (hn : ¬Good S) : Gap S := by
  obtain ⟨a,b,sa,sb,ha,hab⟩ := positives hs hn
  by_cases h : S 0 → b = 2*a
  · obtain ⟨c,sc,hc,ca,cb⟩ := third_positive hs hn a b ha h
    by_cases lt : c < a
    · exact positive_triple_gap S sc sa sb hc lt hab
    by_cases gt : b < c
    · exact positive_triple_gap S sa sb sc ha hab gt
    exact positive_triple_gap S sa sc sb ha (by grind) (by grind)
  have s₀ : S 0 := by grind
  by_cases narrow : b < 2*a
  · exact narrow_gap S s₀ sa sb ha hab narrow
  exact crossing_gap S sa sa sb s₀ ha (by grind) (by grind) ha (by grind)

end Support
