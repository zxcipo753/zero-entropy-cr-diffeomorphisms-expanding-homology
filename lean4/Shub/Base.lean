module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Shub
def lam : ℝ := (3 + Real.sqrt 5) / 2

theorem lam_eq : lam ^ 2 = 3 * lam - 1 := by
  unfold lam
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem lam_two : 2 < lam := by
  unfold lam
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

theorem lam_pos : 0 < lam := by linarith [lam_two]

theorem lam_three : lam < 3 := by nlinarith [lam_eq, lam_two]

end Shub
