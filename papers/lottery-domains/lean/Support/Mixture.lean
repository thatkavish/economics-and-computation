module
public import Support.Average

/-!
# A scaled coupling certificate

Rents and masses are in units of money, with total mass g (the value gap).
These lemmas generalize the round 3 rational coupling. They do not require
any division by a probability or any decision procedure for ordering the field.
-/
@[expose] public section
namespace Support
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

open Tag

structure Rents (K : Type) where
  b₁ : K
  b₂ : K
  d₁ : K
  d₂ : K
  e : K
  T : K

structure Side (g e b d : K) : Prop where
  nonneg : 0 ≤ b
  bd : b ≤ d
  upper : d ≤ g
  de : d ≤ e
  ed : e-d ≤ g

structure Admissible (g : K) (r : Rents K) : Prop where
  one : Side g r.e r.b₁ r.d₁
  two : Side g r.e r.b₂ r.d₂
  total : r.T ≤ r.e
  both : r.T ≤ r.d₁ + r.d₂
  first : r.T ≤ 2*r.d₁ + r.b₂
  second : r.T ≤ 2*r.d₂ + r.b₁

def top (w : Tag → K) := w N + w F + w G + w S
def mid (w : Tag → K) := w M + w P + w Q + w L

/-- All constraints needed for the final typewise comparison. -/
structure Moments (g : K) (r : Rents K) (w : Tag → K) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : w X + mid w + top w = g
  e : mid w + 2*top w = r.e
  b₁ : w P + w L + w F + w S = r.b₁
  b₂ : w Q + w L + w G + w S = r.b₂
  d₁ : w P + w L + top w ≤ r.d₁
  d₂ : w Q + w L + top w ≤ r.d₂
  cover : r.T ≤ w P + w Q + w L + 2*top w

private noncomputable def lo (x y : K) : K := by
  classical
  exact if x ≤ y then x else y

private theorem low (x y : K) : lo x y ≤ x ∧ lo x y ≤ y ∧ (lo x y = x ∨ lo x y = y) := by
  unfold lo
  split <;> grind

set_option maxHeartbeats 1500000 in
private theorem levels {g e b₁ b₂ d₁ d₂ : K}
    (h₁ : Side g e b₁ d₁) (h₂ : Side g e b₂ d₂) :
    ∃ w, 0 ≤ w ∧ 0 ≤ e-2*w ∧ 0 ≤ g-e+w ∧
      w ≤ d₁ ∧ w ≤ d₂ ∧ w ≤ e-b₁ ∧ w ≤ e-b₂ ∧
      (w=d₁ ∨ w=d₂ ∨ w=e-b₁ ∨ w=e-b₂ ∨ 2*w=e) := by
  obtain ⟨_,_,_,_,_⟩ := h₁
  obtain ⟨_,_,_,_,_⟩ := h₂
  let x := lo d₁ d₂
  let y := lo (e-b₁) (e-b₂)
  have hx := low d₁ d₂
  have hy := low (e-b₁) (e-b₂)
  have hz := low x y
  have hw := low (lo x y) (e/2)
  refine ⟨lo (lo x y) (e/2), ?_⟩
  grind (splits := 30)

private theorem flag {g e b d w : K}
    (h : Side g e b d) (hw : 0 ≤ w) (hv : 0 ≤ e-2*w)
    (hd : w ≤ d) (hb : w ≤ e-b) :
    ∃ s, 0 ≤ s ∧ s ≤ e-2*w ∧ 0 ≤ b-s ∧ b-s ≤ w ∧ w+s ≤ d ∧
      (s=b ∨ s=d-w ∨ s=e-2*w) := by
  obtain ⟨_,_,_,_,_⟩ := h
  have h₁ := low b (d-w)
  have h₂ := low (lo b (d-w)) (e-2*w)
  refine ⟨lo (lo b (d-w)) (e-2*w), ?_⟩
  grind

private theorem couple {v a b : K} (ha : 0 ≤ a) (ha' : a ≤ v) (hb : 0 ≤ b) (hb' : b ≤ v) :
    ∃ n p q r : K, 0 ≤ n ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      n+p+q+r = v ∧ p+r = a ∧ q+r = b ∧ (p+q+r = v ∨ p+q+r = a+b) := by
  let u := lo v (a+b)
  have h := low v (a+b)
  exact ⟨v-u,u-b,u-a,a+b-u,by grind⟩

set_option maxHeartbeats 1500000 in
private theorem cover_sum {g : K} {r : Rents K} {w s t : K}
    (h : Admissible g r)
    (hw : w=r.d₁ ∨ w=r.d₂ ∨ w=r.e-r.b₁ ∨ w=r.e-r.b₂ ∨ 2*w=r.e)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : s=r.b₁ ∨ s=r.d₁-w ∨ s=r.e-2*w)
    (h₂ : t=r.b₂ ∨ t=r.d₂-w ∨ t=r.e-2*w) :
    r.T ≤ 2*w+s+t := by
  obtain ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,_,_,_,_⟩ := h
  grind (splits := 30)

/-- Use a coupling of two flags from opposite ends at the middle level.
At the top level only their marginals matter. -/
theorem mixture {g : K} {r : Rents K} (h : Admissible g r) :
    ∃ w, Moments g r w := by
  obtain ⟨w,hw,hv,hx,hd₁,hd₂,hb₁,hb₂,hmin⟩ := levels h.one h.two
  obtain ⟨s,hs,hs',hu,hu',hws,hsmin⟩ := flag h.one hw hv hd₁ hb₁
  obtain ⟨t,ht,ht',hf,hf',hwt,htmin⟩ := flag h.two hw hv hd₂ hb₂
  have hc := cover_sum h hmin hs ht hsmin htmin
  have he := h.total
  clear hmin hsmin htmin
  obtain ⟨m,p,q,l,hm,hp,hq,hl,hm',hp',hq',hu₁⟩ := couple hs hs' ht ht'
  obtain ⟨n,i,j,k,hn,hi,hj,hk,hn',hi',hj',_⟩ := couple hu hu' hf hf'
  refine ⟨row (g-r.e+w) m p q l n i j k, ?_⟩
  constructor
  · intro a; cases a <;> simp only [row] <;> assumption
  all_goals simp only [mid,top,row] <;> grind

end Support
