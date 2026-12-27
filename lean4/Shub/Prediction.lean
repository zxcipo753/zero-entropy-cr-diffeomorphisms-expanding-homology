module
public import Shub.Base
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace Shub
open scoped ENat

/-- Index m denotes m+1 steps from preparation to read. -/
def wedge (J m : ℕ) := (Finset.Icc 1 (J*(m+2))).filter (fun n => m+1 ≤ J*(n+1))

theorem wedge_size (J m : ℕ) : (wedge J m).card ≤ J*(m+2) := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp

def major (J : ℕ) (H L : ℝ) (m : ℕ) : ℝ :=
  (J : ℝ) * (H^(J+1))^2 * ((m : ℝ) + 2) * (H^(J+1)/L)^m

theorem major_summable (J : ℕ) {H L : ℝ} (hH : 1 ≤ H) (hL : H^(J+1) < L) :
    Summable (major J H L) := by
  have hp : 0 < H := by linarith
  have hl : 0 < L := (by positivity : 0 < H^(J+1)).trans hL
  let q := H^(J+1)/L
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < q by unfold q; positivity)]
    exact (div_lt_one hl).mpr hL
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
    ((summable_geometric_of_norm_lt_one hq).mul_left 2)).mul_left ((J : ℝ)*(H^(J+1))^2)
  unfold major
  simpa only [q, pow_one, ← add_mul, mul_assoc] using h

theorem major_identity (J m : ℕ) (H L : ℝ) :
    ((J*(m+2) : ℕ) : ℝ) * (L⁻¹ ^ m * H^((J+1)*(m+2))) = major J H L m := by
  unfold major
  rw [pow_mul, pow_add, div_eq_mul_inv, mul_pow]
  push_cast
  ring

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def row (J : ℕ) (L : ℝ) (B : ℕ → ℕ → E → V) (m : ℕ) : E → V :=
  ∑ n ∈ wedge J m, (L⁻¹ ^ m) • B n (m+1)

def prediction (J : ℕ) (L : ℝ) (B : ℕ → ℕ → E → V) (x : E) :=
  ∑' m, row J L B m x

theorem row_bound (J : ℕ) {H L : ℝ} (hH : 1 ≤ H) (hL : H^(J+1) < L)
    {B : ℕ → ℕ → E → V} (smooth : ∀ n m, ContDiff ℝ 1 (B n m))
    (bound : ∀ k : ℕ, k ≤ 1 → ∀ n m, n ∈ wedge J m → ∀ x,
      ‖iteratedFDeriv ℝ k (B n (m+1)) x‖ ≤ H^(n+m+2))
    (k m : ℕ) (hk : k ≤ 1) (x : E) :
    ‖iteratedFDeriv ℝ k (row J L B m) x‖ ≤ major J H L m := by
  have hp : 0 < H := by linarith
  have hl : 0 < L := (by positivity : 0 < H^(J+1)).trans hL
  have c (n : ℕ) : ContDiffAt ℝ k (B n (m+1)) x :=
    ((smooth n _).of_le (by exact_mod_cast hk)).contDiffAt
  unfold row
  rw [iteratedFDeriv_sum_apply (f := fun i => L⁻¹ ^ m • B i (m+1)) (fun i _ => (c i).const_smul (L⁻¹ ^ m)), ← major_identity]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ wedge J m, L⁻¹ ^ m * H^((J+1)*(m+2)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [iteratedFDeriv_const_smul_apply (c n), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (bound k hk n m hn x).trans (pow_le_pow_right₀ hH ?_)
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      rw [Nat.add_mul, one_mul]
      omega
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast wedge_size J m) (by positivity)

theorem prediction_C1 [CompleteSpace V] (J : ℕ) {H L : ℝ}
    (hH : 1 ≤ H) (hL : H^(J+1) < L)
    {B : ℕ → ℕ → E → V} (smooth : ∀ n m, ContDiff ℝ 1 (B n m))
    (bound : ∀ k : ℕ, k ≤ 1 → ∀ n m, n ∈ wedge J m → ∀ x,
      ‖iteratedFDeriv ℝ k (B n (m+1)) x‖ ≤ H^(n+m+2)) :
    ContDiff ℝ 1 (prediction J L B) := by
  have hs (m : ℕ) : ContDiff ℝ 1 (row J L B m) := by
    unfold row
    rw [show (∑ n ∈ wedge J m, L⁻¹ ^ m • B n (m+1)) =
        fun x => ∑ n ∈ wedge J m, (L⁻¹ ^ m • B n (m+1)) x by ext; rw [Finset.sum_apply]]
    exact ContDiff.sum (f := fun i => L⁻¹ ^ m • B i (m+1)) (s := wedge J m)
      fun n _ => (smooth n _).const_smul (L⁻¹ ^ m)
  exact contDiff_tsum (N := (1 : ℕ∞)) (v := fun _ => major J H L) hs
    (fun _ _ => major_summable J hH hL)
    (fun k m x hk => row_bound J hH hL smooth bound k m (by exact_mod_cast hk) x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem prediction_hit (J : ℕ) (L : ℝ) (B : ℕ → ℕ → E → V) (x : E) (n m : ℕ)
    (hn : n ∈ wedge J m)
    (isolated : ∀ i j, i ∈ wedge J j → B i (j+1) x ≠ 0 → i = n ∧ j = m) :
    prediction J L B x = (L⁻¹ ^ m) • B n (m+1) x := by
  unfold prediction
  rw [tsum_eq_single m]
  · rw [row, Finset.sum_apply, Finset.sum_eq_single_of_mem n hn]
    · rfl
    · intro i hi hne
      have h : B i (m+1) x = 0 := by_contra fun h => hne (isolated _ _ hi h).1
      simp [h]
  · intro j hne
    rw [row, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have h : B i (j+1) x = 0 := by_contra fun h => hne (isolated _ _ hi h).2
    simp [h]

end Shub
