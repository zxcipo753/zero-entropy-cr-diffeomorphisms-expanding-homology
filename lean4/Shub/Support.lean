module
public import Shub.Symbolic
public import Shub.Pinning
public import Mathlib.Dynamics.TopologicalEntropy.Semiconj

@[expose] public section
noncomputable section
namespace Shub
open Dynamics ExpGrowth Filter Set MeasureTheory
open scoped ENNReal Uniformity

theorem mesh (Z : Type*) [PseudoMetricSpace Z] [CompactSpace Z] (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ c : Z → Fin m, ∀ x y, c x = c y → dist x y < ε := by
  obtain ⟨s, _, hs, h⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Z)) (half_pos hε)
  have h' (x : Z) : ∃ i : s, dist x i.val < ε/2 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h (mem_univ x))
    obtain ⟨hi', hb⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, hi'⟩, hb⟩
  choose c hc using h'
  let _ := hs.fintype
  refine ⟨_, fun x => Fintype.equivFin s (c x), ?_⟩
  intro x y e
  have a := hc x
  rw [(Fintype.equivFin s).injective e] at a
  linarith [dist_triangle_right x y (c y).val, hc y]

theorem fixed_entropy {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (hc : Continuous f) (h : ∃ x, f x = x) :
    coverEntropy f {x | f x = x} = 0 := by
  let K := {x | f x = x}
  have inv : MapsTo f K K := fun x hx => congrArg f hx
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_eq hc continuous_id).isCompact
  rw [← coverEntropy_restrict inv]
  obtain ⟨x,hx⟩ := h
  have eq : inv.restrict f K K = id := funext fun y => Subtype.ext y.property
  rw [eq]
  refine le_antisymm (iSup₂_le fun U hu => ?_) (coverEntropy_nonneg _ ⟨⟨x,hx⟩, mem_univ _⟩)
  obtain ⟨ε,hε,sub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨m,c,hc'⟩ := mesh K ε hε
  have hm : 0 < m := (c ⟨x,hx⟩).pos
  rw [← expGrowthSup_const (b := (m:ℝ≥0∞)) (by positivity) (by simp)]
  apply expGrowthSup_monotone
  intro n
  have a := cover_of_code id U n c (fun y z e => mem_dynEntourage.mpr
    fun k _ => by simpa using (show (y,z) ∈ U from sub (hc' _ _ e)))
  rw [Fintype.card_fin] at a
  exact (ENat.toENNReal_mono a).trans (by simp)

theorem double_support {X : Type*} [MetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (F : X ≃ᵐ X) (hc : Continuous F)
    (hf : MeasurePreserving F μ μ) (P N : Set X) (cover : P ∪ N = univ)
    (plus : trapping F P) (minus : trapping F.symm N) :
    (∀ᵐ x ∂μ, F x = x) ∧ coverEntropy F {x | F x = x} = 0 := by
  have h := pin_double F.toEquiv hf (MeasurePreserving.symm F hf) P N cover plus minus
  exact ⟨h, fixed_entropy F hc h.exists⟩

def threshold (t : ℤ → ℝ) (h : Monotone t) (u : ℝ) : Passage :=
  ⟨fun i => decide (u ≤ t i), by
    intro i j e
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun a => a.trans (h e)⟩

theorem clock_shift (t : ℤ → ℝ) (h : Monotone t) (u : ℝ) (k : ℤ) :
    threshold (fun i => t (i+k)) (fun _ _ e => h (add_le_add_left e _)) u =
    shift k (threshold t h u) := rfl

end Shub
