module
public import StableMenus.Auxiliary
public import StableMenus.Choice
public import Mathlib.Analysis.Real.Sqrt

/-!
# One committee followed by deletions

Protect goods with at least t first choices as in Fish, Gonczarowski and
Hart, Lemma A.4. A single committee serves the remaining electorate. The
pruning argument in Fish's WithContextUpper trial 1, Step 4, bounds the
increase in demand for each outsider by t−1 per deletion.
-/

@[expose] public section
namespace Walras.Menus.Analysis
open PublicGoods
variable {G V : Type} [DecidableEq G]

private theorem trim (P : List V) (r : V → G → ℕ) (U L : List G) (T : ℕ)
    (nl : L.Nodup) (locked : ∀ x ∈ L, T < demand r P (U.erase x) x) (k : ℕ)
    (M : List G) (nd : M.Nodup) (sub : M ⊆ U) (inc : L ⊆ M)
    (small : M.length ≤ L.length + k) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧ viable r P N T ∧
      ∀ j, demand r P N j ≤ demand r P M j + k*T := by
  induction k generalizing M with
  | _ =>
    by_cases ok : viable r P M T
    · exact ⟨M,nd,sub,ok,fun j => Nat.le_add_right ..⟩
    unfold viable at ok
    push Not at ok
    obtain ⟨x,hx,hbad⟩ := ok
    have notlock : x ∉ L := by
      intro h
      apply (not_lt_of_ge hbad)
      apply lt_of_lt_of_le (locked x h)
      apply demand_anti
      intro y hy
      obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hy
      exact (List.mem_erase_of_ne ne).mpr (sub mem)
    have keep : L ⊆ M.erase x := by
      intro y hy
      exact nd.mem_erase_iff.mpr ⟨fun e => notlock (e ▸ hy),inc hy⟩
    have len : (M.erase x).length+1=M.length := by
      rw [List.length_erase_of_mem hx]
      have := List.length_pos_of_mem hx
      omega
    have lower := (nl.subperm keep).length_le
    first | omega |
      rename_i k ih
      obtain ⟨N,a,b,c,d⟩ := ih (M.erase x) (nd.erase x)
        (fun {_} h => sub (List.erase_subset h)) keep (by omega)
      refine ⟨N,a,b,c,fun j => ?_⟩
      have h := close_one r P M x [] j
      simp only [List.append_nil] at h
      have bd : demand r (P.filter (PublicGoods.wants r (M.erase x) x)) [] j ≤ T :=
        le_trans (List.length_filter_le _ _) hbad
      rw [Nat.succ_mul]
      have := d j
      omega

/-- Applying the paper's k+1 committee estimate also covers k = 0.
The bound counts only the unprotected goods that could be deleted. -/
theorem one_committee (P : List V) (U : List G) (nd : U.Nodup) (r : V → G → ℕ)
    (hs : Lower.strict r) (t u k : ℕ) (ht : 2 ≤ t)
    (hu : ((k : ℝ) + (4911 / 1000 : ℝ) * U.length / (k + 1)) * ((t : ℝ) - 1) < u) :
    ∃ M, Stable P U r t u M := by
  let T := t-1
  let L := U.filter (fun x => decide (T < demand r P (U.erase x) x))
  let D := U.filter (fun x => decide (demand r P (U.erase x) x ≤ T))
  let A := P.filter (fun v => U.any (fun j => PublicGoods.wants r L j v))
  have size : A.length ≤ U.length*T := by
    unfold A
    rw [← List.countP_eq_length_filter]
    apply le_trans (union_bound (events:=D)
      (e:=fun x => PublicGoods.wants r (U.erase x) x) ?_)
    · apply le_trans (sum_mono (g:=fun _ => T) ?_)
      · simpa [List.map_const'] using
          (Nat.mul_le_mul_right T (show D.length ≤ U.length from List.length_filter_le _ _))
      · intro i hi
        rw [List.countP_eq_length_filter]
        exact of_decide_eq_true (List.mem_filter.mp hi).2
    · intro v _ hv
      obtain ⟨j,hj,w⟩ := List.any_eq_true.mp hv
      obtain ⟨pos,better⟩ := PublicGoods.wants_iff.mp w
      rcases unique_or_abstain hs v U with none | ⟨x,hx,_⟩
      · exact absurd (none j hj) (Nat.ne_of_gt pos)
      have low : demand r P (U.erase x) x ≤ T := by
        by_contra! high
        exact (not_lt_of_ge (hx.2.2 j hj)) (better x
          (List.mem_filter.mpr ⟨hx.1,decide_eq_true high⟩))
      refine ⟨x,List.mem_filter.mpr ⟨hx.1,decide_eq_true low⟩,
        PublicGoods.wants_iff.mpr ⟨hx.2.1,?_⟩⟩
      intro y hy
      obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hy
      exact lt_of_le_of_ne (hx.2.2 y mem) (fun e => ne (hs v x y hx.2.1 e.symm).symm)
  obtain ⟨R,_,subR,card,bound⟩ := committee_real r U A k
  let M := (L ++ R).dedup
  have sub : M ⊆ U := by
    intro x hx
    rcases List.mem_append.mp (List.mem_dedup.mp hx) with h | h
    · exact (List.mem_filter.mp h).1
    · exact subR h
  have inc : L ⊆ M := fun {_} h => List.mem_dedup.mpr (List.mem_append.mpr (.inl h))
  have incR : R ⊆ M := fun {_} h => List.mem_dedup.mpr (List.mem_append.mpr (.inr h))
  have small : M.length ≤ L.length+k := by
    apply le_trans (List.dedup_sublist _).length_le
    rw [List.length_append]
    omega
  obtain ⟨N,a,b,c,d⟩ := trim P r U L T (nd.filter _) (fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2) k M (List.nodup_dedup _) sub inc small
  refine ⟨N,a,b,fun x hx => ?_,fun j hj _ => ?_⟩
  · have := c x hx
    unfold T at this
    omega
  have charge : demand r P M j ≤ demand r A R j := by
    unfold demand A
    rw [List.filter_filter, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro v _ hv
    obtain ⟨hp,top⟩ := PublicGoods.wants_iff.mp hv
    rw [Bool.and_eq_true]
    exact ⟨PublicGoods.wants_iff.mpr ⟨hp, fun x hx => top x (incR hx)⟩,
      List.any_eq_true.mpr ⟨j,hj,PublicGoods.wants_iff.mpr ⟨hp,fun x hx => top x (inc hx)⟩⟩⟩
  have sz : (A.length : ℝ) ≤ (U.length : ℝ)*T := by exact_mod_cast size
  have q := (bound j hj).trans (mul_le_mul_of_nonneg_left sz (by norm_num))
  have w : (demand r A R j : ℝ) ≤ (4911/1000 : ℝ) * U.length / (k + 1)*T := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    simpa [mul_assoc] using q
  have z : ((demand r A R j + k*T : ℕ) : ℝ) < u := by
    rw [show (t : ℝ)-1 = T by unfold T; rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one],
      add_mul] at hu
    push_cast
    linarith
  exact lt_of_le_of_lt ((d j).trans (Nat.add_le_add_right charge _)) (by exact_mod_cast z)

/-- For k > 0 the earlier k-denominator estimate in Charikar, Ramakrishnan
and Wang, Theorem 4, suffices for this comparison. We derive it here by
weakening the k+1 estimate proved in this project. -/
theorem committee_comparison {G V : Type} [DecidableEq G]
    (P : List V) (U : List G) (nd : U.Nodup) (r : V → G → ℕ)
    (hs : Lower.strict r) (t u k : ℕ) (ht : 2 ≤ t) (hk : 0 < k)
    (hu : ((k : ℝ) + 4911 * U.length / (1000 * (k : ℝ))) * ((t : ℝ) - 1) < u) :
    ∃ M, Stable P U r t u M := by
  have h : 0 ≤ (t : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ t by omega)
  apply one_committee P U nd r hs t u k ht
  apply lt_of_le_of_lt _ hu
  apply mul_le_mul_of_nonneg_right _ h
  apply add_le_add (le_refl _)
  calc
    _ ≤ 4911 / 1000 * U.length / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by ring

/-- At k = floor(sqrt(C g)), the additional unit in the denominator
fully absorbs the rounding cost. -/
theorem sqrt_comparison (P : List V) (U : List G) (nd : U.Nodup) (r : V → G → ℕ)
    (hs : Lower.strict r) (t u : ℕ) (ht : 2 ≤ t)
    (hu : 2 * Real.sqrt ((4911 / 1000 : ℝ) * U.length) * ((t : ℝ) - 1) < u) :
    ∃ M, Stable P U r t u M := by
  let a := (4911 / 1000 : ℝ) * U.length
  let b := Real.sqrt a
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have top := Nat.lt_floor_add_one b
  have le : a / ((⌊b⌋₊ : ℝ) + 1) ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    calc
      a = b * b := (Real.mul_self_sqrt ha).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left top.le hb
  have h : 0 ≤ (t : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ t by omega)
  apply one_committee P U nd r hs t u ⌊b⌋₊ ht
  apply lt_of_le_of_lt _ hu
  apply mul_le_mul_of_nonneg_right _ h
  change (⌊b⌋₊ : ℝ) + a / ((⌊b⌋₊ : ℝ) + 1) ≤ 2 * b
  rw [two_mul]
  exact add_le_add (Nat.floor_le hb) le

end Walras.Menus.Analysis
