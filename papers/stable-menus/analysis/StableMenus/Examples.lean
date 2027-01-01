module
public import StableMenus.Model

@[expose] public section
namespace Walras.Menus.Analysis
open Lower

/-- At g=2^20 and t=2, the uniform and optimized integer cutoffs in §4. -/
theorem upper_examples :
    let g : ℕ := 2^20
    let K := (2*g).log2 + 1
    K = 22 ∧ 2613*K^2/1000 + 1 = 1265 ∧ sharpFee g 1 23 + 1 = 863 := by
  decide +kernel

/-- Exact table entries (goods, voters, T, U) before rounding the ratio column. -/
theorem lower_table :
    ([1,2,3,4] : List ℕ).map (fun n => ((3 : ℕ)^n, mass n, cut n, attack n)) =
    [(3,3,1,2), (9,27,3,8), (27,2187,81,224), (81,14348907,177147,490112)] := by
  decide +kernel

theorem depth_six :
    attack 6 = 4343832630428277249217783808 ∧
    cut 6 = 1570042899082081611640534563 ∧
    2766696778137641396 * cut 6 < 1000000000000000000 * attack 6 := by
  decide +kernel

/-- The 27-good example rules out 8/3 before any replication or limit. -/
theorem finite_witness :
    (8 : ℝ) / 3 < (224 - 1) / (82 - 1) ∧
    ∃ (X Y : Type) (P : List X) (U : List Y) (r : X → Y → ℕ),
      P.length = 2187 ∧ U.length = 27 ∧ U.Nodup ∧ (∀ y, y ∈ U) ∧
      strict r ∧ (∀ v y, 0 < r v y) ∧
      ∀ [DecidableEq Y], ¬ ∃ M, Stable P U r 82 224 M := by
  exact ⟨by norm_num, complete_lower 3 1 27 82 224 (by decide) (by decide) (by decide)⟩

end Walras.Menus.Analysis
