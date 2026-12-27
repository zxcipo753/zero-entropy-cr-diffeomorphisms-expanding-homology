module
public import Shub.IterateJets
public import Shub.FiniteSeries

@[expose] public section
noncomputable section
namespace Shub
open scoped ContDiff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p f : E → E} {R W L : ℝ}

/-- Positive derivatives only, so the lifted clock may be unbounded. -/
def StepBounds (R : ℝ) (g : E → E) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ R) ∧
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ (i+1) g y‖ ≤ C

/-- Current, past and future data are differentiated in all variables together. -/
def history (p f : E → E) (n m : ℕ) (x : E) := (x, p^[n] x, f^[m] x)

theorem history_smooth (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f) (n m : ℕ) :
    ContDiff ℝ ∞ (history p f n m) :=
  contDiff_id.prodMk ((smooth_iterate hp n).prodMk (smooth_iterate hf m))

theorem history_jets (hR : 1 < R) (hp : StepBounds R p) (hf : StepBounds R f) (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n m i : ℕ), 1 ≤ i → i ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ i (history p f n m) x‖ ≤ (D * R^(n+m+1))^i := by
  obtain ⟨A, ha, a⟩ := iterate_jets hp.1 hR hp.2.1 hp.2.2 r
  obtain ⟨B, hb, b⟩ := iterate_jets hf.1 hR hf.2.1 hf.2.2 r
  refine ⟨max A B, ha.trans (le_max_left ..), ?_⟩
  intro n m i hi hir x
  have ra : 0 < A := by linarith
  have rb : 0 < B := by linarith
  have rp : 0 < R := by linarith
  change ‖iteratedFDeriv ℝ i (fun y => (id y, (fun z => (p^[n] z, f^[m] z)) y)) x‖ ≤ _
  rw [iteratedFDeriv_prodMk (contDiff_id (𝕜 := ℝ) (n := ∞)).contDiffAt
    ((smooth_iterate hp.1 n).prodMk (smooth_iterate hf.1 m)).contDiffAt (by simp),
    iteratedFDeriv_prodMk (smooth_iterate hp.1 n).contDiffAt
      (smooth_iterate hf.1 m).contDiffAt (by simp),
    ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
  have aux (q : ℕ) (hq : q ≤ n+m+1) :
      ‖iteratedFDeriv ℝ i p^[q] x‖ ≤ (max A B * R^(n+m+1))^i :=
    (a q i hi hir x).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hR.le hq) (by positivity) (by positivity)) i)
  exact max_le (aux 0 (by omega)) (max_le (aux n (by omega))
    ((b m i hi hir x).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (le_max_right ..) (pow_le_pow_right₀ hR.le (by omega))
        (by positivity) (by positivity)) i)))

/-- The outer family includes all three windows and the smoothed motion data.
Its argument consists of independent samples, before iteration. -/
def channel (p f : E → E) (w : ℕ → E × E × E → V) (n m : ℕ) :=
  w (n+m) ∘ history p f n m

variable {w : ℕ → E × E × E → V} {C : ℕ → ℝ}

def SampleBounds (W : ℝ) (C : ℕ → ℝ) (w : ℕ → E × E × E → V) : Prop :=
  (∀ N, ContDiff ℝ ∞ (w N)) ∧ (∀ k, 0 ≤ C k) ∧
  ∀ k, ∀ i ≤ k, ∀ N y, ‖iteratedFDeriv ℝ i (w N) y‖ ≤ C k * W^(i*(N+1))

theorem channel_jets (hR : 1 < R) (hW : 1 ≤ W) (hp : StepBounds R p)
    (hf : StepBounds R f) (hw : SampleBounds W C w) (J r : ℕ) :
    ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧ JetBound J r (W*R) A (channel p f w) := by
  obtain ⟨D, hd, h⟩ := history_jets hR hp hf r
  have dp : 0 < D := by linarith
  refine ⟨fun k => k.factorial * C k * D^k, fun k => by have := hw.2.1 k; positivity, ?_⟩
  intro k hk n m _ x
  unfold channel
  refine (norm_iteratedFDeriv_comp_le (hw.1 _) (history_smooth hp.1 hf.1 _ _)
    (n := k) (by simp) x (C := C k * W^(k*((n+(m+1))+1))) (D := D * R^(n+(m+1)+1))
    (fun i hi => (hw.2.2 k i hi _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hW (Nat.mul_le_mul_right _ hi)) (hw.2.1 _)))
    (fun i hi hik => h _ _ i hi (hik.trans hk) x)).trans ?_
  rw [mul_pow D, ← pow_mul, Nat.mul_comm (n+(m+1)+1) k, mul_pow W,
    show n+(m+1)+1 = n+m+2 by omega]
  exact le_of_eq (by ring)

/-- L, R, W and both steps are fixed outside the quantifier over orders. -/
theorem all_finite_prediction [CompleteSpace V] (J : ℕ) (hR : 1 < R) (hW : 1 ≤ W)
    (hp : StepBounds R p) (hf : StepBounds R f) (hw : SampleBounds W C w)
    (gain : 2 * (W*R)^(J+1) < L) :
    ∀ r : ℕ, 1 ≤ r → ContDiff ℝ r (prediction J (L^r) (channel p f w)) := by
  intro r hr
  obtain ⟨A, ha, hj⟩ := channel_jets hR hW hp hf hw J r
  exact (prediction_Cr hr (one_le_mul_of_one_le_of_one_le hW hR.le) gain ha
    (fun n m => ((hw.1 _).comp (history_smooth hp.1 hf.1 n m)).of_le (by simp)) hj).1

end Shub
