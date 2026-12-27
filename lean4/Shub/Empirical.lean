module
public import Shub.Support
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.DiracProba

@[expose] public section
noncomputable section
namespace Shub
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : X → X}

def fixedMass (f : X → X) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving f μ μ → ∀ᵐ x ∂μ, f x = x

theorem empirical_limit (hf : Continuous f) (x : ℕ → X) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (μ : ProbabilityMeasure X)
    (acc : MapClusterPt μ atTop (fun i => (empiricalMeasure f (x i) (n i)).toProbabilityMeasure)) :
    MeasurePreserving f μ μ := by
  refine ⟨hf.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
  apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf acc (g := g)
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖g‖)).comp
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_id (x := (atTop : Filter ℕ))) |>.comp hn)
  apply squeeze_zero_norm _ ht
  intro i
  change ‖(∫ y, (g ∘ f) y ∂empiricalMeasure f (x i) (n i)) -
    ∫ y, g y ∂empiricalMeasure f (x i) (n i)‖ ≤ 2 * ‖g‖ / ((n i + 1 : ℕ) : ℝ)
  rw [integral_empiricalMeasure_eq_birkhoffaverage, integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring NNReal ℝ, birkhoffAverage_apply_congr_ring NNReal ℝ,
    birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub, birkhoffSum_comp,
    ← Pi.sub_apply, birkhoffSum_comp_sub_birkhoffSum]
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Pi.sub_apply, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))

/-- The starting point may vary with the length of the orbit segment. -/
theorem uniform_average (hf : Continuous f) (pin : fixedMass f)
    {φ : X → ℝ} (hc : Continuous φ) {b a : ℝ}
    (bound : ∀ x, f x = x → φ x ≤ b) (gap : b < a) :
    ∀ᶠ n : ℕ in atTop, ∀ x, birkhoffSum f φ n x ≤ (n:ℝ)*a := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ x, birkhoffSum f φ (n+1) x ≤ ((n+1:ℕ):ℝ)*a by
    obtain ⟨m,hm⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (m+1)] with k hk
    cases k with
    | zero => omega
    | succ k => exact hm k (by omega)
  by_contra h
  rw [not_eventually, frequently_atTop] at h
  push Not at h
  choose n hle x hx using h
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono hle tendsto_id
  obtain ⟨μ,_,acc⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun i => (empiricalMeasure f (x i) (n i)).toProbabilityMeasure) (f := atTop) (by simp)
  have inv := empirical_limit hf x n hn μ acc
  have hi : (∫ y, φ y ∂μ) ≤ b := by
    calc
      _ ≤ ∫ _ : X, b ∂μ := integral_mono_ae (hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _)
        ((pin μ inferInstance inv).mono bound)
      _ = b := by simp
  obtain ⟨U,_,hu⟩ := mapClusterPt_iff_ultrafilter.mp acc
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu
    (BoundedContinuousFunction.mkOfCompact ⟨φ,hc⟩)
  apply (hi.trans_lt gap).not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun i => ?_)
  change a ≤ ∫ y, φ y ∂empiricalMeasure f (x i) (n i)
  rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring
    (R := NNReal) (S := ℝ), birkhoffAverage, smul_eq_mul, le_inv_mul_iff₀ (by positivity)]
  exact (hx i).le

end Shub
