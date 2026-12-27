module
public import Shub.Base
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
namespace Shub
open Filter MeasureTheory Set Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → X}

/-- Bounded cumulative drift vanishes along almost every entire forward orbit. -/
theorem clock_stops (hf : MeasurePreserving f μ μ)
    (D : X → ℝ) (hc : Continuous D) (hp : ∀ x, 0 ≤ D x)
    (budget : ∀ x n, ∑ j ∈ Finset.range n, D (f^[j] x) ≤ 450) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, D (f^[n] x) = 0 := by
  have hz : ∀ᵐ x ∂μ, D x = 0 := by
    filter_upwards [hf.conservative.ae_frequently_mem_of_mem_nhds] with x hr
    apply le_antisymm _ (hp x)
    by_contra! h
    have a := summable_of_sum_range_le (f := fun j => D (f^[j] x)) (fun j => hp _) (budget x)
    have b := a.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos h))
    have u := hr {y | D x / 2 < D y}
      (hc.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self h)))
    obtain ⟨n,hn,hn'⟩ := (u.and_eventually b).exists
    exact lt_asymm hn hn'
  exact ae_all_iff.mpr fun n => (hf.iterate n).quasiMeasurePreserving.ae hz

omit [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
theorem select_component {ι : Type*} [Countable ι] (hf : Ergodic f μ)
    (C : ι → Set X) (meas : ∀ i, MeasurableSet (C i))
    (inv : ∀ i, MapsTo f (C i) (C i)) (full : ∀ᵐ x ∂μ, ∃ i, x ∈ C i) :
    ∃ i, ∀ᵐ x ∂μ, x ∈ C i := by
  by_contra h
  have none (i : ι) : ∀ᵐ x ∂μ, x ∉ C i := by
    rcases hf.ae_empty_or_univ_of_ae_le_preimage (meas i).nullMeasurableSet
      (Eventually.of_forall (fun _ hx => inv i hx)) with e | e
    · filter_upwards [e] with x hx
      exact fun h' => (show x ∈ (∅ : Set X) from hx ▸ h')
    · exfalso
      apply h
      refine ⟨i, ?_⟩
      filter_upwards [e] with x hx
      exact hx.symm ▸ mem_univ x
  obtain ⟨x,⟨i,hi⟩,hn⟩ := (full.and (ae_all_iff.mpr none)).exists
  exact hn i hi

/-- Ergodic selection for a countable trapping family with contracting gauges. -/
theorem ergodic_pin {ι : Type*} [Countable ι] (hf : Ergodic f μ)
    (D : X → ℝ) (hc : Continuous D) (hp : ∀ x, 0 ≤ D x)
    (budget : ∀ x n, ∑ j ∈ Finset.range n, D (f^[j] x) ≤ 450)
    (C : ι → Set X) (meas : ∀ i, MeasurableSet (C i))
    (inv : ∀ i, MapsTo f (C i) (C i)) (stall : ∀ x, D x = 0 → ∃ i, x ∈ C i)
    (r : ι → X → ℝ) (cont : ∀ i, Continuous (r i))
    (nonneg : ∀ i x, 0 ≤ r i x)
    (shrinkage : ∀ i, ∀ x ∈ C i, r i (f x) ≤ r i x / 2) :
    ∃ i, ∀ᵐ x ∂μ, x ∈ C i ∧ r i x = 0 := by
  have st := clock_stops hf.toMeasurePreserving D hc hp budget
  obtain ⟨i, hi⟩ := select_component hf C meas inv (st.mono fun x h => stall x (h 0))
  refine ⟨i, ?_⟩
  filter_upwards [hi, hf.toMeasurePreserving.conservative.ae_frequently_mem_of_mem_nhds]
    with x hx hr
  refine ⟨hx, le_antisymm ?_ (nonneg i x)⟩
  by_contra! h
  have hu := hr {y | r i x / 2 < r i y}
    ((cont i).continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self h)))
  obtain ⟨n,hn,hn'⟩ := (hu.and_eventually (eventually_ge_atTop 1)).exists
  have down (m : ℕ) : r i (f^[m] x) ≤ r i x := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [iterate_succ_apply']
      exact (shrinkage i _ ((inv i).iterate m hx)).trans (by linarith)
  cases n with
  | zero => omega
  | succ n =>
    rw [iterate_succ_apply'] at hn
    exact not_lt_of_ge ((shrinkage i _ ((inv i).iterate n hx)).trans
      (div_le_div_of_nonneg_right (down n) (by norm_num))) hn

end Shub
