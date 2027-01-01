module
public import Sharp.Extremizers
public import Sharp.Independent

/-!
# Sharp comparison with the better of separate sales and bundling

Only the bundle price a + c + t need be added to the four pairs of
individual prices. The other bundle prices are weakly dominated by
individual sales. The proof for independent valuations still goes
through because the omitted mixed deterministic row is itself weakly
dominated by one of the lottery rows.
-/

@[expose] public section
noncomputable section
namespace Sharp
open Support Support.Binary

/-- Best of the four individual price pairs and the bundle at a+c+t. -/
def SimpleRev (a c t : ℝ) (w : Four ℝ) : ℝ :=
  let m := w.l+w.i+w.j+w.e
  max (max (m*a) ((w.i+w.e)*(a+1)) + max (m*c) ((w.j+w.e)*(c+t)))
      ((w.i+w.j+w.e)*(a+c+t))

/-- The bound on the unrestricted optimum and an attaining law of mass 1. -/
def SimpleTight (k : ℝ) : Prop :=
  (∀ a c t w, Fits true a c t w →
    ∃ R : ℝ, Optimum false (μ a c t w) R ∧ R ≤ k * SimpleRev a c t w) ∧
  (∃ a c t w, Fits true a c t w ∧ w.l+w.i+w.j+w.e = 1 ∧
    0 < SimpleRev a c t w ∧ Optimum false (μ a c t w) (k * SimpleRev a c t w))

private theorem simple_bound (a c t : ℝ) (w : Four ℝ)
    (hf : Fits true a c t w) (q : ℝ) (hq : 0 < q) (hqe : q^2+q = 1) :
    ∀ p ∈ mix a c t ++ det a c t, value w p ≤ (1+q^5)*SimpleRev a c t w := by
  rcases hf with ⟨⟨ha,hc,ht,ht',hl,hi,hj,he⟩,hprod⟩
  let D := SimpleRev a c t w
  let m := w.l+w.i+w.j+w.e
  have sep : max (m*a) ((w.i+w.e)*(a+1)) + max (m*c) ((w.j+w.e)*(c+t)) ≤ D :=
    le_max_left ..
  have bundle : (w.i+w.j+w.e)*(a+c+t) ≤ D := le_max_right ..
  have hd : 0 ≤ D := le_trans (by positivity) bundle
  rw [← max_add_add_right, max_le_iff, ← max_add_add_left, ← max_add_add_left,
    max_le_iff, max_le_iff] at sep
  dsimp only [m] at sep
  obtain ⟨⟨h2,h3⟩,h4,h1⟩ := sep
  have hdk : D ≤ (1+q^5)*D := le_mul_of_one_le_left hd (by simp; positivity)
  obtain ⟨h7,h8⟩ := independent_lottery_upper a c t w.l w.i w.j w.e D ha hc ht ht'
    hl hi hj he hd (by linarith only [h1]) (by linarith only [h2])
    (by linarith only [h3]) (by linarith only [h4]) bundle (hprod rfl) q hq hqe
  change ∀ p ∈ mix a c t ++ det a c t, value w p ≤ (1+q^5)*D
  simp only [List.forall_mem_append, mix, det, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, value]
  exact ⟨⟨by linarith only [h7], by linarith only [h8]⟩, by linarith only [h1,hdk],
    by linarith only [h2,hdk], by linarith only [h3,hdk], by linarith only [h4,hdk],
    by linarith only [h7,mul_nonneg (mul_nonneg hj ha) ht.le],by linarith only [bundle,hdk]⟩

/-- The same constant as for comparison to optimal deterministic menus. -/
theorem simple_sharp (q : ℝ) (hq : 0 < q) (hqe : q^2+q = 1) : SimpleTight (1+q^5) := by
  constructor
  · intro a c t w hf
    obtain ⟨_,⟨p,hp,_,hr,hr'⟩⟩ := exact_binary _ _ _ _ hf.1
    exact ⟨value w p,⟨hr,hr'⟩,simple_bound a c t w hf q hq hqe p hp⟩
  · have hu : RowBound true (1+q^5) := by
      intro a c t l i j e D ha hc ht ht' hl hi hj he hd h1 h2 h3 h4 h5 h6 hind
      exact independent_upper a c t l i j e D ha hc ht ht' hl hi hj he hd h1 h2 h3 h4 h5 h6
        (hind rfl) q hq hqe
    let w : Four ℝ := ⟨q^2,q^3,q^3,q^4⟩
    obtain ⟨hf,mass,_,opt⟩ := product_witness q hq hqe hu
    have eq : SimpleRev q (q^2) q w = 1 := by
      have e1 := congrArg (fun x : ℝ => q*x) hqe
      have e2 := congrArg (fun x : ℝ => q^2*x) hqe
      have e3 := congrArg (fun x : ℝ => q^3*x) hqe
      have e4 := congrArg (fun x : ℝ => q^4*x) hqe
      dsimp only [SimpleRev,w]
      rw [max_eq_left (a := _*q) (by linarith only [hqe,e1,e2,e3,e4]),
        max_eq_left (a := _*q^2) (by linarith only [hqe,e1,e2,e3,e4]),
        max_eq_left (by linarith only [hqe,e1,e2,e3,e4])]
      linarith only [hqe,e1,e2,e3,e4]
    exact ⟨q,q^2,q,w,hf,mass,by rw [eq]; norm_num,by rw [eq]; exact opt⟩

/-! ## All real posted prices -/

/-- Contribution of mass m with value v at price p, with purchase on ties. -/
def Receipt (m v p : ℝ) : ℝ := if p ≤ v then m*p else 0

def SeparateSale (a c t : ℝ) (w : Four ℝ) (p r : ℝ) : ℝ :=
  Receipt (w.l+w.j) a p + Receipt (w.i+w.e) (a+1) p +
  (Receipt (w.l+w.i) c r + Receipt (w.j+w.e) (c+t) r)

def BundleSale (a c t : ℝ) (w : Four ℝ) (p : ℝ) : ℝ :=
  Receipt w.l (a+c) p + Receipt w.i (a+c+1) p +
  Receipt w.j (a+c+t) p + Receipt w.e (a+c+1+t) p

private theorem one_price (l h u v m : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hu : 0 ≤ u) (huv : u < v) (hm : m = l+h) :
    IsGreatest {r | ∃ p, r = Receipt l u p + Receipt h v p} (max (m*u) (h*v)) := by
  constructor
  · rcases le_total (m*u) (h*v) with h1 | h1
    · exact ⟨v,by rw [max_eq_right h1]; simp [Receipt,huv.not_ge]⟩
    · exact ⟨u,by rw [max_eq_left h1,hm]; simp [Receipt,huv.le,add_mul]⟩
  · rintro r ⟨p,rfl⟩
    by_cases h1 : p ≤ u
    · simp only [Receipt,ite_eq_left h1,ite_eq_left (h1.trans huv.le)]
      rw [← add_mul,← hm]
      exact (mul_le_mul_of_nonneg_left h1 (hm.symm ▸ add_nonneg hl hh)).trans (le_max_left ..)
    by_cases h2 : p ≤ v
    · simp only [Receipt,ite_eq_right h1,ite_eq_left h2,zero_add]
      exact (mul_le_mul_of_nonneg_left h2 hh).trans (le_max_right ..)
    simp only [Receipt,ite_eq_right h1,ite_eq_right h2,zero_add]
    exact (mul_nonneg hh (hu.trans huv.le)).trans (le_max_right ..)

/-- The five candidates implement the full benchmark at arbitrary real
posted prices. This identification does not use independence. -/
theorem simple_optimal (a c t : ℝ) (w : Four ℝ) (hv : valid a c t w) :
    IsGreatest {r | (∃ p z, r = SeparateSale a c t w p z) ∨ (∃ p, r = BundleSale a c t w p)}
      (SimpleRev a c t w) := by
  obtain ⟨ha,hc,ht,ht',hl,hi,hj,he⟩ := hv
  let m := w.l+w.i+w.j+w.e
  let f := max (m*a) ((w.i+w.e)*(a+1))
  let g := max (m*c) ((w.j+w.e)*(c+t))
  let b := (w.i+w.j+w.e)*(a+c+t)
  have fs := one_price (w.l+w.j) (w.i+w.e) a (a+1) m
    (by positivity) (by positivity) ha (by linarith) (by dsimp only [m]; ring)
  have gs := one_price (w.l+w.i) (w.j+w.e) c (c+t) m
    (by positivity) (by positivity) hc (by linarith) (by dsimp only [m]; ring)
  have hsep : f+g ≤ SimpleRev a c t w := le_max_left ..
  have hb : b ≤ SimpleRev a c t w := le_max_right ..
  constructor
  · rcases le_total b (f+g) with h | h
    · obtain ⟨p,hp⟩ := fs.1
      obtain ⟨z,hz⟩ := gs.1
      left
      refine ⟨p,z,?_⟩
      exact (max_eq_left h).trans (congrArg₂ (· + ·) hp hz)
    · right
      refine ⟨a+c+t,(max_eq_right h).trans ?_⟩
      simp only [b,BundleSale,Receipt,ite_eq_right (show ¬a+c+t ≤ a+c by linarith),
        ite_eq_left (show a+c+t ≤ a+c+1 by linarith),ite_eq_left le_rfl,
        ite_eq_left (show a+c+t ≤ a+c+1+t by linarith)]
      ring
  · rintro r (⟨p,z,rfl⟩|⟨p,rfl⟩)
    · exact (add_le_add (fs.2 ⟨p,rfl⟩) (gs.2 ⟨z,rfl⟩)).trans hsep
    have mm : 0 ≤ m := by dsimp [m]; positivity
    by_cases h1 : p ≤ a+c
    · simp only [BundleSale,Receipt,ite_eq_left h1,ite_eq_left (show p ≤ a+c+1 by linarith),
        ite_eq_left (show p ≤ a+c+t by linarith),ite_eq_left (show p ≤ a+c+1+t by linarith)]
      apply le_trans _ hsep
      have low : m*a + m*c ≤ f+g := add_le_add (le_max_left ..) (le_max_left ..)
      apply le_trans _ low
      dsimp only [m] at mm ⊢
      linarith only [mul_le_mul_of_nonneg_left h1 mm]
    by_cases h2 : p ≤ a+c+t
    · simp only [BundleSale,Receipt,ite_eq_right h1,ite_eq_left h2,ite_eq_left (show p ≤ a+c+1 by linarith),
        ite_eq_left (show p ≤ a+c+1+t by linarith)]
      apply le_trans _ hb
      unfold b
      linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ w.i+w.j+w.e by positivity)]
    by_cases h3 : p ≤ a+c+1
    · simp only [BundleSale,Receipt,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,
        ite_eq_left (show p ≤ a+c+1+t by linarith)]
      have both : (w.i+w.e)*(a+1) + m*c ≤ f+g := add_le_add (le_max_right ..) (le_max_left ..)
      apply le_trans _ (both.trans hsep)
      dsimp only [m]
      linarith only [mul_le_mul_of_nonneg_left h3 (add_nonneg hi he),mul_nonneg (add_nonneg hl hj) hc]
    by_cases h4 : p ≤ a+c+1+t
    · simp only [BundleSale,Receipt,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4]
      have top : (w.i+w.e)*(a+1) + (w.j+w.e)*(c+t) ≤ f+g :=
        add_le_add (le_max_right ..) (le_max_right ..)
      apply le_trans _ (top.trans hsep)
      linarith only [mul_le_mul_of_nonneg_left h4 he,mul_nonneg hi (show 0 ≤ a+1 by positivity),
        mul_nonneg hj (add_nonneg hc ht.le)]
    simp only [BundleSale,Receipt,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,zero_add]
    exact le_trans (by unfold b; positivity) hb

end Sharp
