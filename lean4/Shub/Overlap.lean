module
public import Shub.Base
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Shub

theorem tube_separation (d w : ℝ) (d0 : 0 ≤ d) (lower : 4*d/3 ≤ w)
    (normal : w^2 ≤ 18000*(1/1000000)*d^2) : d = 0 := by
  nlinarith [sq_nonneg d, pow_le_pow_left₀ (by linarith : 0 ≤ 4*d/3) lower 2]

/-- A missing operation may be padded by an identity step. -/
theorem error_chain {C η e₀ e₁ e₂ e₃ : ℝ} (hc : 2 ≤ C) (scale : η = 1/(128*C^4))
    (a : e₀ ≤ C*η) (b : e₁ ≤ C*(e₀+η)) (c : e₂ ≤ C*(e₁+η))
    (d : e₃ ≤ C*(e₂+η)) : e₃ ≤ 1/64 := by
  have h : 0 < C := by linarith
  have he : 0 < η := by rw [scale]; positivity
  have bound : e₃ ≤ (C^4+C^3+C^2+C)*η := by
    calc
      _ ≤ C*(C*(C*(C*η+η)+η)+η) := by
        apply d.trans
        gcongr
        apply c.trans
        gcongr
        apply b.trans
        gcongr
      _ = _ := by ring
  have coeff : C^4+C^3+C^2+C ≤ 2*C^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ C^3 by positivity),
      mul_le_mul_of_nonneg_right hc (sq_nonneg C), mul_le_mul_of_nonneg_right hc h.le]
  apply bound.trans
  apply (mul_le_mul_of_nonneg_right coeff he.le).trans
  rw [scale]
  field_simp
  norm_num

theorem overlap {C η e₀ e₁ e₂ e₃ u v w h : ℝ}
    (hc : 2 ≤ C) (scale : η = 1/(128*C^4))
    (a : e₀ ≤ C*η) (b : e₁ ≤ C*(e₀+η)) (c : e₂ ≤ C*(e₁+η))
    (d : e₃ ≤ C*(e₂+η)) (height : |h-w| ≤ 2*e₃)
    (full : 7/2 ≤ u ∨ 7/2 ≤ w) (north : 7/2 ≤ u → u ≤ v)
    (weak : v ≤ w) : 3 < h := by
  have endHeight := error_chain hc scale a b c d
  have high : 7/2 ≤ w := full.elim (fun e => e.trans ((north e).trans weak)) id
  linarith [(abs_le.mp height).1]

theorem consecutive {x y : ℝ} (hx : |x| ≤ 3/5) (hy : |y| ≤ 3/5)
    (k : ℕ) (step : y = x+k) : k ≤ 1 := by
  have hk : (k:ℝ) < 2 := by linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]
  have : k < 2 := by exact_mod_cast hk
  omega

end Shub
