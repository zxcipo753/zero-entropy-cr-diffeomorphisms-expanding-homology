module
public import Shub.Homology
public import Shub.Growth

@[expose] public section
noncomputable section
namespace Shub
open Matrix Filter Dynamics Set

def slope (rev : Bool) : ℝ := if rev then 1-lam else lam-2

theorem expanding_row (rev : Bool) (n : ℕ) :
    let A := (block rev : Matrix Bit Bit ℤ)^n
    (A 0 0 : ℝ) + A 0 1 * slope rev = lam^n := by
  have pair (i : Bit) : ((block rev : Matrix Bit Bit ℤ) i 0 : ℝ) +
      (block rev : Matrix Bit Bit ℤ) i 1 * slope rev = lam * ![1, slope rev] i := by
    cases rev <;> fin_cases i <;> norm_num [block,slope] <;> nlinarith [lam_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pow_succ,pow_succ,mul_apply,mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
    push_cast
    have p := pair 0
    have q := pair 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one, mul_one] at p q
    rw [← ih]
    linear_combination (↑(((block rev : Matrix Bit Bit ℤ)^n) 0 0) : ℝ) * p +
      (↑(((block rev : Matrix Bit Bit ℤ)^n) 0 1) : ℝ) * q

end Shub
