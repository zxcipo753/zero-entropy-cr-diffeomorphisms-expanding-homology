module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Shub.Base

@[expose] public section
noncomputable section
namespace Shub
open scoped ContDiff
open Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g f : E → E} {R D C : ℝ}

/-- Coefficient for the positive-index part of the Leibniz sum for D(g ∘ f). -/
def cost (j : ℕ) (C : ℝ) :=
  ∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ) * (i+1).factorial * C

/-- Isolate the top derivative of f with coefficient R, without a factorial loss. -/
theorem jet_step (j : ℕ) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hR : ∀ y, ‖fderiv ℝ g y‖ ≤ R) (hC : 0 ≤ C)
    (bound : ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ (i+1) g y‖ ≤ C)
    (x : E) (hD : 0 ≤ D)
    (lower : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ (j+1) (g ∘ f) x‖ ≤ cost j C * D^(j+1) +
      R * ‖iteratedFDeriv ℝ (j+1) f x‖ := by
  have dg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have df : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  let A := ContinuousLinearMap.compL ℝ E E E
  have e : fderiv ℝ (g ∘ f) = fun y => A ((fderiv ℝ g ∘ f) y) (fderiv ℝ f y) := by
    funext y
    exact fderiv_comp y (hg.differentiable (by simp) _)
      (hf.differentiable (by simp) _)
  rw [← norm_iteratedFDeriv_fderiv, e]
  refine (A.norm_iteratedFDeriv_le_of_bilinear_of_le_one (dg.comp hf) df x
    (n := j) (by simp) (ContinuousLinearMap.norm_compL_le ..)).trans ?_
  rw [Finset.sum_range_succ', cost, Finset.sum_mul]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := norm_iteratedFDeriv_comp_le dg hf (n := i+1) (by simp) x (C := C) (D := D)
      (fun a ha => by rw [norm_iteratedFDeriv_fderiv]; exact bound a (by omega) _)
      (fun a ha ha' => lower a ha (by omega))
    rw [norm_iteratedFDeriv_fderiv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg (α := ℝ) (j.choose (i+1))))
      (lower (j-(i+1)+1) (by omega) (by omega)) (norm_nonneg _) (by positivity)).trans ?_
    rw [show D^(j+1) = D^(i+1) * D^(j-(i+1)+1) by rw [← pow_add]; congr 1; omega]
    exact le_of_eq (by ring)
  · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
      Nat.sub_zero, norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right (hR _) (norm_nonneg _)

theorem cost_budget (j : ℕ) (hR : 1 < R) (C D : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ cost j C * D^(j+1) + R*M ≤ M * R^(j+1) := by
  by_cases hj : j = 0
  · subst j
    exact ⟨1, le_rfl, by simp [cost]⟩
  have hp : 0 < R^(j+1)-R := sub_pos.mpr (by
    simpa using pow_lt_pow_right₀ hR (show 1 < j+1 by omega))
  let M := max 1 (cost j C * D^(j+1) / (R^(j+1)-R))
  have hm : cost j C * D^(j+1) ≤ M * (R^(j+1)-R) :=
    (div_le_iff₀ hp).mp (le_max_right ..)
  exact ⟨M, le_max_left .., by linarith⟩

theorem smooth_iterate (hg : ContDiff ℝ ∞ g) (q : ℕ) : ContDiff ℝ ∞ g^[q] := by
  induction q with
  | zero => exact contDiff_id
  | succ q ih => rw [iterate_succ']; exact hg.comp ih

/-- The rate R is chosen before the order. No bound on the values of g is required. -/
theorem iterate_jets (hg : ContDiff ℝ ∞ g) (hR : 1 < R)
    (first : ∀ y, ‖fderiv ℝ g y‖ ≤ R)
    (higher : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ (i+1) g y‖ ≤ C)
    (r : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (q i : ℕ), 1 ≤ i → i ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ i g^[q] x‖ ≤ (D * R^q)^i := by
  have rp : 0 < R := by linarith
  induction r with
  | zero => exact ⟨1, le_rfl, fun _ _ hi hi' => by omega⟩
  | succ j ih =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨C, hC, b⟩ := higher j
    obtain ⟨M, hM, hm⟩ := cost_budget j hR C D
    have dp : 0 < D := by linarith
    have mp : 0 < M := by linarith
    have top (q : ℕ) (x : E) :
        ‖iteratedFDeriv ℝ (j+1) g^[q] x‖ ≤ M * (R^q)^(j+1) := by
      induction q with
      | zero =>
        rw [pow_zero, one_pow, mul_one, ← norm_iteratedFDeriv_fderiv, iterate_zero]
        have eid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
          funext fun _ => fderiv_id
        rw [eid]
        by_cases hj : j = 0
        · rw [hj, norm_iteratedFDeriv_zero]
          exact (ContinuousLinearMap.norm_id_le ..).trans hM
        · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
          exact mp.le
      | succ q hq =>
        rw [iterate_succ']
        refine (jet_step j hg (smooth_iterate hg q) first hC b x
          (D := D * R^q) (by positivity) (fun i hi hi' => h q i hi hi' x)).trans ?_
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq rp.le)).trans ?_
        rw [pow_succ R, mul_pow, mul_pow]
        linarith only [mul_le_mul_of_nonneg_right hm
          (show 0 ≤ (R^q)^(j+1) by positivity)]
    refine ⟨max D M, hD.trans (le_max_left ..), ?_⟩
    intro q i hi hi' x
    rcases Nat.eq_or_lt_of_le hi' with e|e
    · subst i
      refine (top q x).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right ((le_max_right D M).trans
        (le_self_pow₀ (hM.trans (le_max_right D M)) (by omega))) (by positivity)
    · exact (h q i hi (by omega) x).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) i)

end Shub
