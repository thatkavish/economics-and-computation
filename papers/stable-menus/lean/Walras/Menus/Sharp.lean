module
public import Walras.Menus.Optimized
public import Walras.Menus.Rate

@[expose] public section

/-! Combining the finite prefix proof and harmonic plan. The actual fee for
a block is obtained by rounding down the scaled fee, once per block. -/
namespace Walras.Menus
open Plan PublicGoods
variable {G V : Type} [DecidableEq G] {s : V → G → Nat} {P : List V} {U : List G}

def Plan.discount (p : Plan) (b : Nat) : Plan :=
  ⟨p.block,p.seats,fun d => p.fee d / b⟩

theorem Plan.cover_discount {p : Plan} {D B b : Nat} (hb : 0 < b)
    (h : p.PathBound D B) : (p.discount b).PathBound D (B/b) := by
  obtain ⟨path,covers,sum⟩ := h
  refine ⟨path,covers,(Nat.le_div_iff_mul_le hb).mpr ?_⟩
  rw [Nat.mul_comm,show (path.map (p.discount b).fee).sum =
      Prefix.total path (p.discount b).fee from rfl,←Prefix.factor]
  apply Nat.le_trans _ sum
  exact Prefix.total_mono (xs:=path) (g:=p.fee) (fun i _ => Nat.mul_div_le _ _)

def ScaledCommittee (s : V → G → Nat) (U : List G) (a b : Nat) : Prop :=
  ∀ (W : List V) (k : Nat), ∃ R : List G, R ⊆ U ∧ R.length ≤ k ∧
    ∀ j ∈ U, b*(k+1)*demand s W R j ≤ a*W.length

omit [DecidableEq G] in
theorem Plan.quality_scaled {p : Plan} {a b H T : Nat}
    (hb : 0 < b) (comm : ScaledCommittee s U a b)
    (h : p.Booked H (a*T)) : (p.discount b).Quality s U T H := by
  intro d hd W hW
  obtain ⟨R,sub,len,good⟩ := comm W (p.seats d)
  refine ⟨R,fun j hj => sub hj,len,?_⟩
  intro j hj
  rw [same_count]
  apply (Nat.le_div_iff_mul_le hb).mpr
  apply Nat.le_of_lt_succ
  have hh := Nat.le_trans (good j hj) (Nat.mul_le_mul_left a hW)
  change b*(p.seats d+1)*demand s W R j ≤ a*((p.block d).length*T) at hh
  rw [Nat.mul_comm (p.block d).length T, ←Nat.mul_assoc a T,
      Nat.mul_comm b (p.seats d+1), Nat.mul_assoc, Nat.mul_comm b (demand s W R j)] at hh
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hh (h d hd))

/-- The sharp schedule transfer for *any* positive rational denominator. -/
theorem optimized_scaled {a b : Nat} (T : Nat) (hb : 0 < b)
    (comm : ScaledCommittee s U a b) {n : Nat} (hg : U.length < slots n) :
    ∃ N, stable s P U N T (optimizedFee U.length (a*T) n / b) := by
  let z := numerator (a*T) n
  let q := denominator U.length n
  have hq : 1 < q := den_pos hg
  have hn : 0 < max 1 z := by omega
  obtain ⟨p, valid, cost⟩ := harmonic_plan (a*T) n (max 1 z) q (.inr hn) (by omega)
  have rhs : q*(a*T*2^n)*n*(n*fac n + harmonic n) ≤
      4 * (max 1 z) * fac n * (slots n - U.length) := by
    have h1 := Nat.mul_le_mul_left q (Nat.le_max_right 1 z)
    have h2 : q*(a*T*2^n)*n*(n*fac n + harmonic n) = q*z := by
      simp only [z, numerator, Nat.mul_assoc]
    rw [h2]
    apply Nat.le_trans h1
    simp only [q, denominator, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.le_refl]
  have h3 := Nat.le_of_mul_le_mul_left (Nat.le_trans cost rhs)
    (Nat.mul_pos (Nat.mul_pos (by decide) hn) (fac_pos n))
  have horizon : U.length + p.spend (slots n) ≤ slots n := by omega
  have he : max 1 z / q = z / q := by
    by_cases hp : 0 < z
    · rw [Nat.max_eq_right hp]
    · rw [show z=0 by omega, Nat.max_eq_left (by decide), Nat.div_eq_of_lt hq, Nat.zero_div]
  have cover := valid.cover
  rw [he] at cover
  obtain ⟨_,st⟩ := repair_le (P:=P) (p:=p.discount b) valid.online
    (quality_scaled hb comm valid.book) horizon
    (fun d hd => cover_discount hb (cover d hd))
  exact convert st

def sharpFee (g T n : Nat) : Nat :=
  optimizedFee g (4911*T) n / 1000

theorem sharp_menu (P : List V) (U : List G) (s : V → G → Nat)
    (T n : Nat) (hg : U.length < 2^n - 1) :
    ∃ N, stable s P U N T (sharpFee U.length T n) :=
  optimized_scaled T (by decide : 0 < 1000) (committee_4911 s U) hg

/-- Both conventional integer thresholds. The height n can be optimized
separately for each g. The leading coefficient of (log₂ g)² is 4911/4000. -/
theorem sharp_threshold (P : List V) (U : List G) (s : V → G → Nat)
    (t u n : Nat) (ht : 2 ≤ t) (hg : U.length < 2^n - 1)
    (hu : sharpFee U.length (t-1) n < u) :
    ∃ N : List G, N.Nodup ∧ N ⊆ U ∧
      (∀ x ∈ N, t ≤ demand s P (N.erase x) x) ∧
      ∀ j ∈ U, j ∉ N → demand s P N j < u := by
  obtain ⟨N, hn, sub, viable, bound⟩ := sharp_menu P U s (t-1) n hg
  refine ⟨N, hn, sub, ?_, ?_⟩
  · intro x hx
    have := viable x hx
    omega
  · exact fun j hj _ => Nat.lt_of_le_of_lt (bound j hj) hu

end Walras.Menus
