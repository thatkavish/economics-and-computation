module
public import Support.Binary.Example
public import Support.Average

/-!
# Four valuation pairs can be necessary

Uses the finite-menu completion theorem in the common model.
All upper bounds below are derived from incentive inequalities, without
the numerical linear programs used to discover this example.
-/
@[expose] public section
namespace Support.FourTypes
open Lean Grind Std OrderedRing
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K]

def Safe3 (x y z : Val K) : Prop :=
  ∀ μ : Law K, (∀ r ∈ μ, 0 ≤ r.2 ∧ (r.1 = x ∨ r.1 = y ∨ r.1 = z)) →
    ∃ d, Winner μ d

private def Pure (m : Rule K) : Prop :=
  Truthful (plane K) m ∧ Deterministic (plane K) m ∧ SellerTies m

private def Row (x y z : Val K) (p q r : K) : Prop :=
  ∃ d, Pure d ∧ p ≤ (d x).p ∧ q ≤ (d y).p ∧ r ≤ (d z).p

private def Likes (x : Val K) (a b c : Offer K) : Prop :=
  0 ≤ util x a ∧ util x b ≤ util x a ∧ util x c ≤ util x a

private theorem attain {x y z : Val K} (a b c : Offer K)
    (hf : ∀ o ∈ [a,b,c], feasible o ∧ pureOffer o)
    (ha : Likes x a b c) (hb : Likes y b a c) (hc : Likes z c a b) :
    Row x y z a.p b.p c.p := by
  refine ⟨sell [a,b,c], ⟨sell_truth _ (fun o h => (hf o h).1), ?_, sell_ties _⟩,
    sell_bound _ _ _ (by simp) ha.1 ?_, sell_bound _ _ _ (by simp) hb.1 ?_,
    sell_bound _ _ _ (by simp) hc.1 ?_⟩
  · intro v _
    rcases List.mem_cons.mp (sell_mem [a,b,c] v) with h|h
    · rw [h]; simp [exitOption,pureOffer]
    exact (hf _ h).2
  all_goals unfold Likes at *; simp; grind

private theorem cover {x y z : Val K} {p q r s t u v w h : K}
    (h0 : Row x y z p q r) (h1 : Row x y z s t u) (h2 : Row x y z v w h)
    (hc : ∀ m : Rule K, Truthful (plane K) m →
      ∃ a b c : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
         (m x).p ≤ a*p+b*s+c*v ∧ (m y).p ≤ a*q+b*t+c*w ∧
         (m z).p ≤ a*r+b*u+c*h) :
    Safe3 x y z := by
  intro μ hm
  obtain ⟨d0,o0,p0,q0,r0⟩ := h0
  obtain ⟨d1,o1,p1,q1,r1⟩ := h1
  obtain ⟨d2,o2,p2,q2,r2⟩ := h2
  let d := Tag.row d0 d1 d2 d0 d0 d0 d0 d0 d0
  have good : ∀ i, Pure (d i) := by intro i; cases i <;> first | exact o0 | exact o1 | exact o2
  suffices ∃ i, Winner μ (d i) from this.elim fun i hi => ⟨d i,hi⟩
  apply Tag.choose d good (fun r hr => (hm r hr).1)
  intro m ok
  obtain ⟨a,b,c,ap,bp,cp,abc,hx,hy,hz⟩ := hc m ok
  refine ⟨Tag.row a b c 0 0 0 0 0 0,1,by grind,?_,?_,?_⟩
  · intro i; cases i <;> simp [Tag.row] <;> grind
  · simp only [Tag.dot,Tag.row]; grind
  · intro k hk
    simp only [Tag.dot,d,Tag.row]
    rcases (hm k hk).2 with hh|hh|hh
    · rw [hh]
      have p' := mul_le_mul_of_nonneg_left p0 ap
      have q' := mul_le_mul_of_nonneg_left p1 bp
      have r' := mul_le_mul_of_nonneg_left p2 cp
      grind
    · rw [hh]
      have p' := mul_le_mul_of_nonneg_left q0 ap
      have q' := mul_le_mul_of_nonneg_left q1 bp
      have r' := mul_le_mul_of_nonneg_left q2 cp
      grind
    · rw [hh]
      have p' := mul_le_mul_of_nonneg_left r0 ap
      have q' := mul_le_mul_of_nonneg_left r1 bp
      have r' := mul_le_mul_of_nonneg_left r2 cp
      grind

/-- The four types are A, B, H, L in that order. -/
abbrev A (K : Type) [Field K] : Val K := (1,0)
abbrev B (K : Type) [Field K] : Val K := (0,1)
abbrev H (K : Type) [Field K] : Val K := (2,2)
abbrev L (K : Type) [Field K] : Val K := (1,3)

private theorem bounds {m : Rule K} (ok : Truthful (plane K) m) :
    let s := (m (A K)).x
    let t := (m (B K)).y
    let h := util (H K) (m (H K))
    let l := util (L K) (m (L K))
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (m (A K)).p ≤ s ∧ (m (B K)).p ≤ t ∧
    s ≤ h ∧ t ≤ h ∧ 2*t ≤ l ∧
    (m (H K)).p ≤ 4-h ∧ (m (H K)).p ≤ 4-3*h+2*l ∧
    (m (L K)).p ≤ 4-l ∧ (m (L K)).p ≤ 4-2*l+h := by
  have ba := ok.box (A K) trivial
  have bb := ok.box (B K) trivial
  have bh := ok.box (H K) trivial
  have bl := ok.box (L K) trivial
  have ar := ok.ir (A K) trivial
  have br := ok.ir (B K) trivial
  have ha := ok.ic (H K) trivial (A K) trivial
  have hb := ok.ic (H K) trivial (B K) trivial
  have lb := ok.ic (L K) trivial (B K) trivial
  have lh := ok.ic (L K) trivial (H K) trivial
  have hl := ok.ic (H K) trivial (L K) trivial
  simp only [A,B,H,L,util,feasible] at *
  grind

private theorem safeABH : Safe3 (A K) (B K) (H K) := by
  have m0 : Row (A K) (B K) (H K) 0 0 4 := by
    apply attain ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨1,1,4⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  have m1 : Row (A K) (B K) (H K) 1 1 3 := by
    apply attain ⟨1,0,1⟩ ⟨0,1,1⟩ ⟨1,1,3⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  apply cover m0 m1 m1
  intro m ok
  have bd := bounds ok
  let s := (m (A K)).x
  let t := (m (B K)).y
  by_cases order : s ≥ t
  · exact ⟨1-s,s,0, by grind⟩
  · exact ⟨1-t,t,0, by grind⟩

private theorem safeABL : Safe3 (A K) (B K) (L K) := by
  have m0 : Row (A K) (B K) (L K) 1 0 4 := by
    apply attain ⟨1,0,1⟩ ⟨0,0,0⟩ ⟨1,1,4⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  have m1 : Row (A K) (B K) (L K) 1 1 2 := by
    apply attain ⟨1,0,1⟩ ⟨0,1,1⟩ ⟨1,1,2⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  apply cover m0 m1 m1
  intro m ok
  have bd := bounds ok
  let t := (m (B K)).y
  exact ⟨1-t,t,0, by grind⟩

private theorem safeAHL : Safe3 (A K) (H K) (L K) := by
  have m0 : Row (A K) (H K) (L K) 0 4 4 := by
    apply attain ⟨0,0,0⟩ ⟨1,1,4⟩ ⟨1,1,4⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  have m1 : Row (A K) (H K) (L K) 1 3 3 := by
    apply attain ⟨1,0,1⟩ ⟨1,1,3⟩ ⟨1,1,3⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  have m2 : Row (A K) (H K) (L K) 1 1 4 := by
    apply attain ⟨1,0,1⟩ ⟨1,0,1⟩ ⟨1,1,4⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  apply cover m0 m1 m2
  intro m ok
  have bd := bounds ok
  let s := (m (A K)).x
  let l := util (L K) (m (L K))
  by_cases order : l ≤ s
  · exact ⟨1-s,l,s-l, by grind⟩
  · exact ⟨1-s,s,0, by grind⟩

private theorem safeBHL : Safe3 (B K) (H K) (L K) := by
  have m0 : Row (B K) (H K) (L K) 0 4 4 := by
    apply attain ⟨0,0,0⟩ ⟨1,1,4⟩ ⟨1,1,4⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  have m1 : Row (B K) (H K) (L K) 1 2 2 := by
    apply attain ⟨0,1,1⟩ ⟨1,1,2⟩ ⟨1,1,2⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  have m2 : Row (B K) (H K) (L K) 1 3 1 := by
    apply attain ⟨0,1,1⟩ ⟨1,1,3⟩ ⟨0,1,1⟩
    all_goals simp [Likes,util,feasible,pureOffer] <;> grind
  apply cover m0 m1 m2
  intro m ok
  have bd := bounds ok
  let t := (m (B K)).y
  let h := util (H K) (m (H K))
  by_cases order : 2*t-h ≤ 0
  · exact ⟨1-t,t,0, by grind⟩
  · exact ⟨1-t,h-t,2*t-h, by grind⟩

def exampleLaw (K : Type) [Field K] : Law K :=
  [(A K,2),(B K,2),(H K,1),(L K,1)]

private theorem upper (pure : Bool) (m : Rule K)
    (ok : Binary.Permitted pure (active (exampleLaw K)) m) :
    revenue (exampleLaw K) m ≤ (if pure then 8 else 9) := by
  have nn : ∀ z ∈ exampleLaw K, 0 ≤ z.2 := by simp [exampleLaw]; grind
  obtain ⟨d,hd,hrev,hpure⟩ := complete nn ok.1
  apply Std.le_trans hrev
  have bds := bounds hd
  simp only [revenue,exampleLaw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  cases pure
  · grind
  · have bits := hpure (ok.2 rfl)
    have ab := (bits (A K) trivial).1
    have bb := (bits (B K) trivial).2
    grind

private theorem optimum (pure : Bool) (os : List (Offer K))
    (hf : ∀ o ∈ os, feasible o)
    (hd : pure = true → ∀ o ∈ os, pureOffer o)
    (lb : (if pure then (8 : K) else 9) ≤ revenue (exampleLaw K) (sell os)) :
    Binary.Optimum pure (exampleLaw K) (if pure then 8 else 9) := by
  have h0 : Binary.Permitted pure (plane K) (sell os) := by
    refine ⟨sell_truth _ hf, ?_⟩
    intro h v _
    rcases List.mem_cons.mp (sell_mem os v) with hv|hv
    · rw [hv]; simp [pureOffer,exitOption]
    exact hd h _ hv
  have h1 : Binary.Permitted pure (active (exampleLaw K)) (sell os) :=
    ⟨⟨fun v _ => h0.1.box v trivial, fun v _ => h0.1.ir v trivial,
      fun v _ w _ => h0.1.ic v trivial w trivial⟩, fun h v _ => h0.2 h v trivial⟩
  exact ⟨⟨sell os,h0,sell_ties _,Std.le_antisymm (upper pure _ h1) lb⟩,upper pure⟩

private theorem pure_opt : Binary.Optimum true (exampleLaw K) 8 := by
  let os : List (Offer K) := [⟨1,1,4⟩]
  apply optimum true os
  · simp [os,feasible]; grind
  · simp [os,pureOffer]
  · have close : ∀ v, 0 ≤ (sell os v).p := by
      intro v
      have m := sell_mem os v
      simp [os,exitOption] at m ⊢
      grind
    have a := close (A K)
    have b := close (B K)
    have h := sell_bound os (H K) ⟨1,1,4⟩ (by simp [os])
      (by simp [util]; grind) (by simp [os])
    have l := sell_bound os (L K) ⟨1,1,4⟩ (by simp [os])
      (by simp [util]; grind) (by simp [os])
    simp only [revenue,exampleLaw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

private theorem lottery_opt : Binary.Optimum false (exampleLaw K) 9 := by
  let os : List (Offer K) := [⟨1,0,1⟩,⟨0,1/2,1/2⟩,⟨1,1,3⟩]
  apply optimum false os
  · simp [os,feasible]; grind
  · simp
  · have a := sell_bound os (A K) ⟨1,0,1⟩ (by simp [os])
      (by simp [util]; grind) (by simp [os,util]; grind)
    have b := sell_bound os (B K) ⟨0,1/2,1/2⟩ (by simp [os])
      (by simp [util]; grind) (by simp [os,util]; grind)
    have h := sell_bound os (H K) ⟨1,1,3⟩ (by simp [os])
      (by simp [util]; grind) (by simp [os,util]; grind)
    have l := sell_bound os (L K) ⟨1,1,3⟩ (by simp [os])
      (by simp [util]; grind) (by simp [os,util]; grind)
    simp only [revenue,exampleLaw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

/-- Every law concentrated on any of the four triples admits a globally
truthful deterministic winner. Yet weights 2,2,1,1 on the four types give
strictly larger revenue with lotteries, even with seller-favorable ties. -/
theorem four_are_necessary :
    Safe3 (A K) (B K) (H K) ∧ Safe3 (A K) (B K) (L K) ∧
    Safe3 (A K) (H K) (L K) ∧ Safe3 (B K) (H K) (L K) ∧
    Binary.Optimum true (exampleLaw K) 8 ∧ Binary.Optimum false (exampleLaw K) 9 ∧
    (8 : K) < 9 :=
  ⟨safeABH, safeABL, safeAHL, safeBHL, pure_opt, lottery_opt, by grind⟩

end Support.FourTypes
