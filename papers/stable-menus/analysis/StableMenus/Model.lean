module
public import Walras.Menus.Barrier
public import Walras.Menus.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Definitions for the two theorems on page 1. The only economic input
is a finite list of ballots and goods, with the outside option at zero. -/
namespace Walras.Menus.Analysis
open PublicGoods
variable {V G : Type}

/-- A menu is tested for current use and for entry by one good at a time. -/
def Stable [DecidableEq G] (P : List V) (U : List G) (r : V → G → ℕ)
    (t u : ℕ) (M : List G) : Prop :=
  M.Nodup ∧ M ⊆ U ∧
  (∀ x ∈ M, t ≤ demand r P (M.erase x) x) ∧
  (∀ j ∈ U, j ∉ M → demand r P M j < u)

/-- The universal premise of Theorem 2, including nonempty goods and
complete strict rankings. No sign or rationality restriction on c. -/
def RealGuarantee (c : ℝ) : Prop :=
  ∀ {X Y : Type} [DecidableEq Y] (P : List X) (U : List Y) (r : X → Y → ℕ),
    0 < U.length → U.Nodup → (∀ y, y ∈ U) →
    Lower.strict r → (∀ v y, 0 < r v y) →
    ∀ t u : ℕ, 2 ≤ t → 0 < u →
      c ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) → ∃ M, Stable P U r t u M

/-- A ratio strictly below U/T is attained or beaten by a finite
replication, despite losing one unit at the entry threshold. -/
theorem replication {c : ℝ} {U T : ℕ} (hu : 0 < U) (ht : 0 < T)
    (hc : c < (U : ℝ) / T) :
    ∃ h : ℕ, 2 ≤ h*T+1 ∧ 0 < h*U ∧
      c ≤ ((↑(h*U) : ℝ) - 1) / ((↑(h*T+1) : ℝ) - 1) := by
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have hgap : 0 < (U : ℝ) - c * T := sub_pos.mpr ((lt_div_iff₀ ht').mp hc)
  obtain ⟨h, hh⟩ := exists_nat_gt (1 / ((U : ℝ) - c * T))
  have hp : (0 : ℝ) < h := lt_trans (one_div_pos.mpr hgap) hh
  have hp' : 0 < h := by exact_mod_cast hp
  refine ⟨h, Nat.succ_le_succ (Nat.mul_pos hp' ht), Nat.mul_pos hp' hu, ?_⟩
  push_cast
  rw [add_sub_cancel_right]
  apply (le_div_iff₀ (mul_pos hp ht')).mpr
  linarith [(div_lt_iff₀ hgap).mp hh]

/-- Every depth gives an actual finite failure at any strictly smaller
real ratio. The witnesses have exactly 3^n goods and h m_n ballots. -/
theorem obstruction {c : ℝ} (n : ℕ)
    (hc : c < (Lower.attack n : ℝ) / Lower.cut n) :
    ∃ (X Y : Type) (P : List X) (U : List Y) (r : X → Y → ℕ) (h t u : ℕ),
      0 < h ∧ P.length = h * Lower.mass n ∧ U.length = 3^n ∧
      U.Nodup ∧ (∀ y, y ∈ U) ∧ Lower.strict r ∧ (∀ v y, 0 < r v y) ∧
      2 ≤ t ∧ 0 < u ∧ c ≤ ((u : ℝ) - 1) / ((t : ℝ) - 1) ∧
      ∀ [DecidableEq Y], ¬ ∃ M, Stable P U r t u M := by
  obtain ⟨h, ht, hu, ratio⟩ := replication (Lower.attack_pos n) (Lower.cut_pos n) hc
  obtain ⟨X,Y,P,U,r,size,goods,nd,full,strict,pos,bad⟩ :=
    Lower.complete_lower n h (3^n) (h * Lower.cut n + 1) (h * Lower.attack n)
      le_rfl (Nat.lt_succ_self _) le_rfl
  exact ⟨X,Y,P,U,r,h,_,_, Nat.pos_of_mul_pos_right hu, size, goods, nd, full,
    strict, pos, ht, hu, ratio, bad⟩

/-- Every universally sufficient real ratio dominates every finite obstruction. -/
theorem necessary_real {c : ℝ} (h : RealGuarantee c) (n : ℕ) :
    (Lower.attack n : ℝ) / Lower.cut n ≤ c := by
  classical
  by_contra! small
  obtain ⟨X,Y,P,U,r,k,t,u,_,_,size,nd,full,strict,pos,ht,hu,ratio,bad⟩ :=
    obstruction n small
  exact bad (h P U r (by rw [size]; exact Nat.pow_pos (by decide)) nd full
    strict pos t u ht hu ratio)

end Walras.Menus.Analysis
