module
public import Shub.TwoWaits

@[expose] public section
noncomputable section
namespace Shub
open scoped ContDiff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b c : ℕ → E × E × E → ℝ} {w : ℕ → E × E × E → V}
  {W R L : ℝ} {A B C D : ℕ → ℝ}

/-- Leibniz distributes exactly i derivatives. Multiplying by another window
enlarges the prefactor but preserves the base W. -/
theorem sample_smul (hW : 1 ≤ W)
    (ha : SampleBounds W A a) (hw : SampleBounds W B w) :
    SampleBounds W (fun k => 2^k * A k * B k) (fun N y => a N y • w N y) := by
  have wp : 0 < W := by linarith
  refine ⟨fun N => (ha.1 N).smul (hw.1 N), fun k => ?_, ?_⟩
  · have := ha.2.1 k
    have := hw.2.1 k
    positivity
  intro k i hi N y
  have ap := ha.2.1 k
  have bp := hw.2.1 k
  refine (norm_iteratedFDeriv_smul_le (ha.1 N) (hw.1 N) y (n := i) (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1),
        (i.choose j : ℝ) * (A k * B k * W^(i*(N+1))) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_range.mp hj
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha.2.2 k j (by omega) N y)
        (Nat.cast_nonneg (α := ℝ) (i.choose j)))
        (hw.2.2 k (i-j) (by omega) N y) (norm_nonneg _) (by positivity)).trans ?_
      rw [show W^(i*(N+1)) = W^(j*(N+1)) * W^((i-j)*(N+1)) by
        rw [← pow_add, ← add_mul, Nat.add_sub_of_le (by omega)]]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      simp only [← mul_assoc]
      gcongr
      norm_num

/-- Three independent window factors and an outer motion function at length N. -/
theorem windowed_prediction [CompleteSpace V] {p f : E → E}
    (J : ℕ) (hR : 1 < R) (hW : 1 ≤ W)
    (hp : StepBounds R p) (hf : StepBounds R f)
    (ha : SampleBounds W A a) (hb : SampleBounds W B b)
    (hc : SampleBounds W C c) (hw : SampleBounds W D w)
    (gain : 2 * (W*R)^(J+1) < L) :
    ∀ r : ℕ, 1 ≤ r → ContDiff ℝ r (prediction J (L^r)
      (channel p f (fun N y => a N y • b N y • c N y • w N y))) :=
  all_finite_prediction J hR hW hp hf
    (sample_smul hW ha (sample_smul hW hb (sample_smul hW hc hw))) gain

end Shub
