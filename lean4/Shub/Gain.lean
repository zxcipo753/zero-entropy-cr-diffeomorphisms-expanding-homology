module
public import Shub.Windows
public import Shub.Register
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Shub
open scoped ContDiff
variable {L τ : ℝ}

theorem gain_exists (J : ℕ) (H F : ℝ) (ht : 0 < τ) :
    ∃ L : ℝ, 2 < L ∧ 2 * H^(J+1) < L ∧ L⁻¹^10 < τ ∧ max 2 F < L^(4*J+100) := by
  obtain ⟨L, hl⟩ := exists_gt (max (max 2 F) (max (2*H^(J+1)) τ⁻¹))
  rcases max_lt_iff.mp hl with ⟨hf, h⟩
  rcases max_lt_iff.mp h with ⟨hg, hi⟩
  have h2 := (le_max_left ..).trans_lt hf
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  refine ⟨L, h2, hg, ?_, hf.trans_le (le_self_pow₀ h1 (by omega))⟩
  exact (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1)
    (by decide : (10:ℕ) ≠ 0)).trans_lt (by simpa using inv_strictAnti₀ (by positivity : 0 < τ⁻¹) hi)

theorem stalled_inverse (hL : 2 ≤ L) (J : ℕ) :
    (1+256*L^2)/L ≤ 257*L ∧ 257*L ≤ L^10 ∧ L^10 ≤ L^(4*J+100) := by
  have hp : 0 < L := by linarith
  refine ⟨(div_le_iff₀ hp).mpr (by nlinarith), ?_, pow_le_pow_right₀ (by linarith) (by omega)⟩
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 9
  rw [show (10:ℕ) = 9+1 by decide, pow_succ]
  exact mul_le_mul_of_nonneg_right (by norm_num at h; linarith) hp.le

theorem gain_growth (J : ℕ) (hL : 2 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r →
      (1+256*(L^r)^2)/(L^r) ≤ (L^r)^(4*J+100) ∧
      Real.log ((L^r)^(4*J+100)) = c*r := by
  have h : 0 < Real.log L := Real.log_pos (by linarith)
  refine ⟨((4*J+100 : ℕ) : ℝ) * Real.log L, by positivity, ?_⟩
  intro r hr
  obtain ⟨a,b,d⟩ := stalled_inverse (hL.le.trans (le_self_pow₀ (by linarith) (by omega :
    r ≠ 0))) J
  refine ⟨a.trans (b.trans d), ?_⟩
  rw [Real.log_pow, Real.log_pow]
  ring

end Shub
