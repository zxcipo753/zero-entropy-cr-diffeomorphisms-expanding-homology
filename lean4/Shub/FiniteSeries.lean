module
public import Shub.Prediction

@[expose] public section
noncomputable section
namespace Shub
open scoped ENat

/-- Order r uses the r-th power of one common gain base. -/
theorem gain_ratio {J r : ℕ} {H L : ℝ} (hr : 1 ≤ r)
    (hH : 1 ≤ H) (hL : 2 * H^(J+1) < L) :
    (H^r)^(J+1) / L^r < (1/2 : ℝ)^r ∧ (1/2 : ℝ)^r ≤ 1/2 := by
  have h : 0 < H := by linarith
  have l : 0 < L := by linarith [show 0 < H^(J+1) by positivity]
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← div_pow]
  exact ⟨pow_lt_pow_left₀ ((div_lt_iff₀ l).mpr (by linarith)) (by positivity)
    (by omega), pow_le_of_le_one (by norm_num) (by norm_num) (by omega)⟩

/-- Sum of the translated polynomial-geometric majorant, starting at index M. -/
theorem dyadic_tail (D : ℝ) (M : ℕ) :
    HasSum (fun i : ℕ => D * ((↑(i+M) : ℝ) + 2) * (1/2 : ℝ)^(i+M))
      (D * (2*M + 6) * (1/2 : ℝ)^M) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1/2 : ℝ)) (by norm_num)
  have a := ((h.add (hasSum_geometric_two.mul_left ((M:ℝ)+2))).mul_left D).mul_right
    ((1/2:ℝ)^M)
  convert a using 1
  · funext i
    rw [pow_add]
    push_cast
    ring
  · ring

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J r : ℕ} {H L : ℝ} {C : ℕ → ℝ} {B : ℕ → ℕ → E → V}

theorem row_smooth (J : ℕ) (L : ℝ) (smooth : ∀ n m, ContDiff ℝ r (B n m)) (m : ℕ) :
    ContDiff ℝ r (row J L B m) := by
  unfold row
  rw [show (∑ n ∈ wedge J m, L⁻¹ ^ m • B n (m+1)) =
      fun x => ∑ n ∈ wedge J m, (L⁻¹ ^ m • B n (m+1)) x by ext; rw [Finset.sum_apply]]
  exact ContDiff.sum (f := fun i => L⁻¹ ^ m • B i (m+1)) (s := wedge J m)
    fun n _ => (smooth n _).const_smul (L⁻¹ ^ m)

/-- The full jet estimate is needed only on the delay wedge. -/
def JetBound (J r : ℕ) (H : ℝ) (C : ℕ → ℝ) (B : ℕ → ℕ → E → V) : Prop :=
  ∀ k ≤ r, ∀ n m, n ∈ wedge J m → ∀ x,
    ‖iteratedFDeriv ℝ k (B n (m+1)) x‖ ≤ C k * H^(k*(n+m+2))

theorem row_jet (hr : 1 ≤ r) (hH : 1 ≤ H) (hL : 2 * H^(J+1) < L)
    (hC : ∀ k, 0 ≤ C k) (smooth : ∀ n m, ContDiff ℝ r (B n m))
    (jets : JetBound J r H C B) (k m : ℕ) (hk : k ≤ r) (x : E) :
    ‖iteratedFDeriv ℝ k (row J (L^r) B m) x‖ ≤
      C k * J * ((H^r)^(J+1))^2 * ((m:ℝ)+2) * (1/2:ℝ)^m := by
  have hp : 0 < H := by linarith
  have hl : 0 < L := by linarith [show 0 < H^(J+1) by positivity]
  have hc := hC k
  have c (n : ℕ) : ContDiffAt ℝ k (B n (m+1)) x :=
    ((smooth n _).of_le (by exact_mod_cast hk)).contDiffAt
  unfold row
  rw [iteratedFDeriv_sum_apply (f := fun i => (L^r)⁻¹ ^ m • B i (m+1))
    (fun i _ => (c i).const_smul _)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ wedge J m, C k * ((L^r)⁻¹ ^ m * (H^r)^((J+1)*(m+2))) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [iteratedFDeriv_const_smul_apply (c n), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), mul_left_comm (C k)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (jets k hk n m hn x).trans (mul_le_mul_of_nonneg_left ?_ hc)
      rw [← pow_mul]
      apply pow_le_pow_right₀ hH
      apply Nat.mul_le_mul hk
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      rw [Nat.add_mul, one_mul]
      omega
    _ ≤ C k * major J (H^r) (L^r) m := by
      rw [Finset.sum_const, nsmul_eq_mul, ← major_identity, mul_left_comm (C k) (↑(J*(m+2)) : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast wedge_size J m) (by positivity)
    _ ≤ _ := by
      unfold major
      simp only [← mul_assoc]
      have h := gain_ratio hr hH hL
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (h.1.le.trans h.2) _) (by positivity)

omit [NormedSpace ℝ V] in
/-- Uniform remainder estimate in the target norm, also applicable to multilinear maps. -/
theorem tail_error [CompleteSpace V] {f : ℕ → V} {D : ℝ}
    (hb : ∀ m, ‖f m‖ ≤ D * ((m:ℝ)+2) * (1/2:ℝ)^m) (M : ℕ) :
    ‖(∑' m, f m) - ∑ m ∈ Finset.range M, f m‖ ≤
      D * (2*M+6) * (1/2:ℝ)^M := by
  have s : Summable f := .of_norm_bounded (dyadic_tail D 0).summable (by simpa using hb)
  rw [← s.sum_add_tsum_nat_add M, add_sub_cancel_left, ← (dyadic_tail D M).tsum_eq]
  have ht : Summable (fun i => ‖f (i+M)‖) := .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb (i+M)) (dyadic_tail D M).summable
  exact (norm_tsum_le_tsum_norm ht).trans
    (ht.tsum_le_tsum (fun i => hb (i+M)) (dyadic_tail D M).summable)

/-- Simultaneous control of the input and every mixed derivative, with M complete rows. -/
theorem prediction_Cr [CompleteSpace V] (hr : 1 ≤ r)
    (hH : 1 ≤ H) (hL : 2 * H^(J+1) < L) (hC : ∀ k, 0 ≤ C k)
    (smooth : ∀ n m, ContDiff ℝ r (B n m)) (jets : JetBound J r H C B) :
    ContDiff ℝ r (prediction J (L^r) B) ∧
    ∀ k ≤ r, ∀ (x : E) (M : ℕ),
      ‖iteratedFDeriv ℝ k (prediction J (L^r) B) x -
        ∑ m ∈ Finset.range M, iteratedFDeriv ℝ k (row J (L^r) B m) x‖ ≤
      C k * J * ((H^r)^(J+1))^2 * (2*M+6) * (1/2:ℝ)^M := by
  let D := fun k => C k * J * ((H^r)^(J+1))^2
  let v := fun k (m : ℕ) => D k * ((m:ℝ)+2) * (1/2:ℝ)^m
  have sv (k : ℕ) (_ : (k:ℕ∞) ≤ r) : Summable (v k) := by
    simpa only [v, Nat.add_zero] using (dyadic_tail (D k) 0).summable
  have b (k m : ℕ) (x : E) (hk : (k:ℕ∞) ≤ r) :
      ‖iteratedFDeriv ℝ k (row J (L^r) B m) x‖ ≤ v k m :=
    row_jet hr hH hL hC smooth jets k m (by exact_mod_cast hk) x
  have hs := row_smooth J (L^r) smooth
  refine ⟨contDiff_tsum (N := (r:ℕ∞)) hs sv b, ?_⟩
  intro k hk x M
  have hk' : (k:ℕ∞) ≤ r := by exact_mod_cast hk
  unfold prediction
  rw [iteratedFDeriv_tsum_apply hs sv b hk']
  exact tail_error (D := D k) (fun i => b k i x hk') M

end Shub
