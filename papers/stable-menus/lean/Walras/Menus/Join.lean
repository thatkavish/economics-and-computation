module
public import Walras.Menus.Bridge

@[expose] public section

/-! Integer seat and fee certificates for the general stopping-index construction.
The slots of each plan are numbered 0,...,H-1. The possible stops are 0,...,H. -/
namespace Walras.Menus.Plan

structure Valid (p : Plan) (H A B : Nat) : Prop where
  online : p.Online H
  book : p.Booked H A
  cover : ∀ d, d ≤ H → p.PathBound d B

def empty : Plan := ⟨fun _ => [], fun _ => 0, fun _ => 0⟩

@[simp] theorem empty_spend : empty.spend 0 = 0 := rfl

theorem empty_valid (A B : Nat) : empty.Valid 0 A B := by
  refine ⟨fun i hi => by omega, fun i hi => by omega, ?_⟩
  intro d hd
  refine ⟨[], ⟨by simp, ?_⟩, by simp⟩
  intro i hi
  omega

/-- Offset the second plan by m+1. The extra slot at m insures all the
first m+1 records, including its own. -/
def join (L R : Plan) (m k f : Nat) : Plan where
  block d := if d < m then L.block d else if d = m then List.range (m+1)
    else (R.block (d - (m+1))).map (fun i => m+1+i)
  seats d := if d < m then L.seats d else if d = m then k else R.seats (d - (m+1))
  fee d := if d < m then L.fee d else if d = m then f else R.fee (d - (m+1))

variable {L R : Plan} {m n k f A B B' : Nat}

theorem join_left {d : Nat} (h : d < m) :
    (join L R m k f).block d = L.block d ∧
    (join L R m k f).seats d = L.seats d ∧ (join L R m k f).fee d = L.fee d := by
  simp [join, h]

theorem join_right (d : Nat) :
    (join L R m k f).block (m+1+d) = (R.block d).map (fun i => m+1+i) ∧
    (join L R m k f).seats (m+1+d) = R.seats d ∧
    (join L R m k f).fee (m+1+d) = R.fee d := by
  simp [join, show ¬ m+1+d < m by omega, show m+1+d ≠ m by omega]

theorem spend_join (L R : Plan) (m n k f : Nat) :
    (join L R m k f).spend (m+1+n) = L.spend m + k + R.spend n := by
  have left : ((List.range m).map (join L R m k f).seats) = (List.range m).map L.seats :=
    List.map_congr_left (fun _ hd => (join_left (List.mem_range.mp hd)).2.1)
  have right : ((List.range n).map ((join L R m k f).seats ∘ (fun i => m+1+i))) =
      (List.range n).map R.seats :=
    List.map_congr_left (fun i _ => (join_right i).2.1)
  have mid : (join L R m k f).seats m = k := by simp [join]
  unfold spend
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, right,
    List.range_succ, List.map_append, left, List.sum_append, List.map_singleton, mid]
  simp

theorem path_lo {d : Nat} (h : L.PathBound d B) (hd : d ≤ m) :
    (join L R m k f).PathBound d B := by
  obtain ⟨xs, hx, fee⟩ := h
  have lt : ∀ i ∈ xs, i < m := fun i hi => Nat.lt_of_lt_of_le (hx.1 i hi) hd
  refine ⟨xs, ⟨hx.1, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨d, hd, hit, le⟩ := hx.2 i hi
    refine ⟨d, hd, ?_, le⟩
    rw [(join_left (L:=L) (R:=R) (k:=k) (f:=f) (lt d hd)).1]
    exact hit
  · have ee : xs.map (join L R m k f).fee = xs.map L.fee :=
      List.map_congr_left (fun i hi => (join_left (lt i hi)).2.2)
    rwa [ee]

theorem path_hi {d : Nat} (h : R.PathBound d B') (cost : f+B' ≤ B) :
    (join L R m k f).PathBound (m+1+d) B := by
  obtain ⟨xs, hx, fee⟩ := h
  refine ⟨m :: xs.map (fun i => m+1+i), ⟨?_,?_⟩, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := hx.1 j hj
      omega
  · intro i hi
    by_cases early : i ≤ m
    · refine ⟨m, by simp, ?_, early⟩
      simpa [join] using (show i < m+1 by omega)
    · obtain ⟨a,ha,hb,hc⟩ := hx.2 (i-(m+1)) (by omega)
      refine ⟨m+1+a, List.mem_cons_of_mem m (List.mem_map.mpr ⟨a,ha,rfl⟩), ?_, by omega⟩
      rw [(join_right (L:=L) (R:=R) (m:=m) (k:=k) (f:=f) a).1]
      exact List.mem_map.mpr ⟨i-(m+1),hb,by omega⟩
  · have ee : xs.map ((join L R m k f).fee ∘ (fun i => m+1+i)) = xs.map R.fee :=
      List.map_congr_left (fun i _ => (join_right i).2.2)
    have mid : (join L R m k f).fee m = f := by simp [join]
    rw [List.map_cons, List.sum_cons, List.map_map, ee, mid]
    omega

theorem valid_join (hl : L.Valid m A B) (hr : R.Valid n A B')
    (book : A*(m+1) < (k+1)*(f+1)) (cost : f+B' ≤ B) :
    (join L R m k f).Valid (m+1+n) A B := by
  refine ⟨?_,?_,?_⟩
  · intro d hd i hi
    by_cases lo : d < m
    · simp only [join, lo, ↓reduceIte] at hi
      exact hl.online d lo i hi
    by_cases mid : d = m
    · subst d
      simp [join] at hi
      omega
    · obtain ⟨a,rfl⟩ : ∃ a, d = m+1+a := ⟨d-(m+1),by omega⟩
      rw [(join_right (L:=L) (R:=R) (m:=m) (k:=k) (f:=f) a).1] at hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := hr.online a (by omega) j hj
      omega
  · intro d hd
    by_cases lo : d < m
    · simpa [join,lo] using hl.book d lo
    by_cases mid : d = m
    · subst d
      simpa [join] using book
    · obtain ⟨a,rfl⟩ : ∃ a, d = m+1+a := ⟨d-(m+1),by omega⟩
      obtain ⟨e1,e2,e3⟩ := join_right (L:=L) (R:=R) (m:=m) (k:=k) (f:=f) a
      rw [e1, e2, e3, List.length_map]
      exact hr.book a (by omega)
  · intro d hd
    by_cases lo : d ≤ m
    · exact path_lo (hl.cover d lo) lo
    · obtain ⟨a,rfl⟩ : ∃ a, d = m+1+a := ⟨d-(m+1),by omega⟩
      exact path_hi (hr.cover a (by omega)) cost

end Walras.Menus.Plan
