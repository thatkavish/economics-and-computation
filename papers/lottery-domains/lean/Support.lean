module
public import Support.Positive
public import Support.Negative
public import Support.Binary
public import Support.Binary.Example
public import Support.FourTypes

/-!
# Common support theorem

The finite-law classification applies to arbitrary sets of nonnegative
values. The two directions are stronger than the equivalence individually.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem truthful_restrict {m : Rule K} (hm : Truthful (plane K) m) (T : Val K → Prop) :
    Truthful T m :=
  ⟨fun v _ => hm.box v trivial, fun v _ => hm.ir v trivial,
    fun v _ t _ => hm.ic v trivial t trivial⟩

theorem excludes {S : K → Prop} (gap : Gap S) (h : Universal S) : False := by
  obtain ⟨μ,hμ,_,m,hm,_,hstrict⟩ := gap
  obtain ⟨d,htruth,hdet,_,hmax⟩ := h μ hμ
  have lhs := hstrict d (truthful_restrict htruth _) (fun v _ => hdet v trivial)
  have rhs := hmax m (truthful_restrict hm _)
  grind

/-- Every nonnegative common support has the universal finite-law property
exactly in the two specified cases. Otherwise at most three atoms suffice. -/
theorem classification : Classification K := by
  intro S hs
  have hn := negative S hs
  exact ⟨⟨fun h => Classical.byContradiction (fun bad => excludes (hn bad) h),
    positive S hs⟩,hn⟩

end Support

namespace Support.Binary
open Lean Grind Std OrderedRing
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

private theorem included {a c t : K} (good : a = 0 ∨ t = 1) :
    ∀ p ∈ mix a c t, p ∈ det a c t := by
  intro p hp
  simp only [mix,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · rcases good with rfl|rfl
    · simp [det] <;> grind
    · simp [det] <;> grind
  · rcases good with rfl|rfl <;> simp [det] <;> grind

private theorem crossing {a c t : K} (ha : 0 < a) (hc : 0 ≤ c) (ht : 0 < t) (lt : t < 1) :
    ∀ p ∈ det a c t, value ⟨0,2*a,1,0⟩ p <
      value ⟨0,2*a,1,0⟩ ⟨0,a+c+1,c+t+a*t,a+c+1⟩ := by
  have ac := mul_nonneg (Std.le_of_lt ha) hc
  have atpos := mul_pos ha ht
  have neg := mul_pos ha (show 0 < 1-t by grind)
  intro p hp
  simp only [det,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold value <;> grind

/-- The deterministic property across all binary laws holds exactly for
equal gaps or when the low endpoint of the longer interval is zero. -/
theorem universal_binary (a c t : K) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (∀ w, valid a c t w → ∃ d, Winner (μ a c t w) d) ↔ (a = 0 ∨ t = 1) := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    have ap : 0 < a := by grind
    have tl : t < 1 := by grind
    let w : Four K := ⟨0,2*a,1,0⟩
    have hw : valid a c t w := by unfold w valid; simp; grind
    obtain ⟨d,hdl,hdet,_,optimal⟩ := all w hw
    obtain ⟨p,hp,_,_,bound⟩ := (exact_binary a c t w hw).1
    let q : Four K := ⟨0,a+c+1,c+t+a*t,a+c+1⟩
    obtain ⟨m,hm,_,improve⟩ := implement_mix hw q (by simp [mix,q])
    have low := optimal _ (truthful_restrict hm.1 _)
    have hi := bound d ⟨truthful_restrict hdl _,fun _ v _ => hdet v trivial⟩
    have hstrict : value w p < value w q := crossing ap hc ht tl p hp
    exact Std.not_le_of_gt hstrict (Std.le_trans improve (Std.le_trans low hi))
  · intro good w hw
    obtain ⟨p,hp,best,⟨d,hd,ties,eq⟩,_⟩ := (exact_binary a c t w hw).1
    obtain ⟨q,hq,_,_,bound⟩ := (exact_binary a c t w hw).2
    have mem : q ∈ det a c t := (List.mem_append.mp hq).elim (included good q) id
    refine ⟨d,hd.1,hd.2 rfl,ties,fun m hm => ?_⟩
    rw [eq]
    exact Std.le_trans (bound m ⟨hm,by simp⟩) (best q mem)
end Support.Binary

/-!
# Binary product laws

For nonnegative masses (l,i,j,e), the equation l e = i j is independence
after normalization. It also covers zero marginals and the all-zero law.
-/
namespace Support.Binary
open Lean Grind Std OrderedRing
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- A zero determinant says that table entries times total weight equal
the products of the two corresponding marginal weights. For positive
mass this is independence after dividing each identity by W squared.
No division is needed, so the identities still hold at zero mass. -/
theorem product_marginals_iff (w : Four K) :
    let W := w.l + w.i + w.j + w.e
    w.l * w.e = w.i * w.j ↔
      W * w.l = (w.l + w.j) * (w.l + w.i) ∧
      W * w.i = (w.i + w.e) * (w.l + w.i) ∧
      W * w.j = (w.l + w.j) * (w.j + w.e) ∧
      W * w.e = (w.i + w.e) * (w.j + w.e) := by
  dsimp
  grind

/-- Both conditional markets agree on which first-good price is better.
The inequalities are weak, so a row of mass zero needs no conditioning. -/
private theorem same_sign {l i j e a : K}
    (hl : 0 ≤ l) (hi : 0 ≤ i) (hj : 0 ≤ j) (he : 0 ≤ e)
    (hind : l * e = i * j) :
    (i ≤ a*l ∧ e ≤ a*j) ∨ (a*l ≤ i ∧ a*j ≤ e) := by
  by_cases h : i < a*l
  · have pos : 0 < l := by
      by_cases zero : l = 0
      · subst l; grind
      grind
    have h1 := mul_nonneg (show 0 ≤ a*l - i by grind) hj
    exact Or.inl ⟨by grind, by
      apply Classical.byContradiction
      intro bad
      have h2 := mul_pos pos (show 0 < e - a*j by grind)
      grind⟩
  by_cases g : e < a*j
  · have pos : 0 < j := by
      by_cases zero : j = 0
      · subst j; grind
      grind
    have h1 := mul_nonneg hl (show 0 ≤ a*j - e by grind)
    exact Or.inl ⟨by
      apply Classical.byContradiction
      intro bad
      have h2 := mul_pos (show 0 < i - a*l by grind) pos
      grind, by grind⟩
  exact Or.inr ⟨by grind,by grind⟩

private theorem free_low {a t : K} {w : Four K} (hw : valid a 0 t w)
    (hind : w.l * w.e = w.i * w.j) :
    ∀ q ∈ mix a 0 t, ∃ p ∈ det a 0 t, value w q ≤ value w p := by
  obtain ⟨_,_,ht,hu,hl,hi,hj,he⟩ := hw
  have nt : 0 ≤ t := Std.le_of_lt ht
  have nst : 0 ≤ 1-t := by grind
  intro q hq
  simp only [mix,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases same_sign (a := a) hl hi hj he hind with h|h
  · have h1 := mul_nonneg nt (show 0 ≤ a*w.l-w.i by grind)
    have h2 := mul_nonneg nst (show 0 ≤ a*w.j-w.e by grind)
    refine ⟨⟨a,a,a+0+t,a+0+t⟩,by simp [det],?_⟩
    rcases hq with rfl|rfl <;> unfold value <;> grind
  · have h1 := mul_nonneg nst (show 0 ≤ w.i-a*w.l by grind)
    have h2 := mul_nonneg nt (show 0 ≤ w.e-a*w.j by grind)
    refine ⟨⟨0,a+1,0+t,a+0+1+t⟩,by simp [det],?_⟩
    rcases hq with rfl|rfl <;> unfold value <;> grind

/-- Independent high-type probabilities a/(a+1), c/(c+t) make each
standalone posted-price comparison a tie. The lottery beats every pure row. -/
private theorem strict_gain {a c t : K}
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < t) (lt : t < 1) :
    ∀ p ∈ det a c t, value ⟨t,a*t,c,a*c⟩ p <
      value ⟨t,a*t,c,a*c⟩ ⟨0,a+c+1,c+t+a*t,a+c+1⟩ := by
  have h1 := mul_pos (mul_pos ha hc) ht
  have h2 := mul_pos (mul_pos ha ht) (show 0 < 1-t by grind)
  intro p hp
  simp only [det,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold value <;> grind

/-- For independent binary values, each law admits some globally truthful
deterministic optimum exactly in the three cases below. The cross product
identity is equivalent to independence when total mass is positive. -/
theorem universal_product (a c t : K) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (∀ w, valid a c t w → w.l * w.e = w.i * w.j → ∃ d, Winner (μ a c t w) d) ↔
      (a = 0 ∨ c = 0 ∨ t = 1) := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    have ap : 0 < a := by grind
    have cp : 0 < c := by grind
    have tl : t < 1 := by grind
    let w : Four K := ⟨t,a*t,c,a*c⟩
    have hw : valid a c t w :=
      ⟨ha,hc,ht,ht',Std.le_of_lt ht,mul_nonneg ha (Std.le_of_lt ht),hc,mul_nonneg ha hc⟩
    obtain ⟨d,hdl,hdet,_,optimal⟩ := all w hw (by unfold w; dsimp; grind)
    obtain ⟨p,hp,_,_,bound⟩ := (exact_binary a c t w hw).1
    let q : Four K := ⟨0,a+c+1,c+t+a*t,a+c+1⟩
    obtain ⟨m,hm,_,improve⟩ := implement_mix hw q (by simp [mix,q])
    have low := optimal _ (truthful_restrict hm.1 _)
    have hi := bound d ⟨truthful_restrict hdl _,fun _ v _ => hdet v trivial⟩
    have hstrict : value w p < value w q := strict_gain ap cp ht tl p hp
    exact Std.not_le_of_gt hstrict (Std.le_trans improve (Std.le_trans low hi))
  · intro good w hw hind
    by_cases both : a = 0 ∨ t = 1
    · exact (universal_binary a c t ha hc ht ht').mpr both w hw
    have zero : c = 0 := by grind
    subst c
    obtain ⟨p,_,best,⟨d,hd,ties,eq⟩,_⟩ := (exact_binary a 0 t w hw).1
    obtain ⟨q,hq,_,_,bound⟩ := (exact_binary a 0 t w hw).2
    refine ⟨d,hd.1,hd.2 rfl,ties,fun m hm => ?_⟩
    rw [eq]
    apply Std.le_trans (bound m ⟨hm,by simp⟩)
    rcases List.mem_append.mp hq with lottery|pure
    · obtain ⟨r,hr,win⟩ := free_low hw hind q lottery
      exact Std.le_trans win (best r hr)
    · exact best q pure

end Support.Binary
