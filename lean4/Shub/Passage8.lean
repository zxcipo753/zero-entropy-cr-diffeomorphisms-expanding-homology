module
public import Shub.V2Register

@[expose] public section
noncomputable section
namespace Shub
open Function

theorem memory8 {k n m : ℕ} (hk : 50 ≤ k) (hn : n ≤ k+16) (hm : m ≤ 2*n+171)
    {L : ℝ} (h : 2 < L) : L^(16+m) * (L⁻¹)^(8*k) ≤ (L⁻¹)^81 := by
  have lp : 0 < L := by linarith
  rw [inv_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

/-- Consecutive positive reads. Pull back each target before averaging. -/
theorem normalized8 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : V ≃ V) (x : V) (L μ γ : ℝ) (m : ℕ) :
    let y := R x
    γ • (L ^ (1-(m:ℝ)+μ) • x) +
      (1-γ) • (L ^ (1-((m+1:ℕ):ℝ)+(μ+1)) • R.symm y) =
        L ^ (1-(m:ℝ)+μ) • x := by
  dsimp only
  rw [R.symm_apply_apply,Nat.cast_succ,show 1-((m:ℝ)+1)+(μ+1) = 1-m+μ by ring,
    ← add_smul,add_sub_cancel,one_smul]

/-- No linearity is needed for the moving coordinate system. -/
def path8 {V : Type*} (C : ℕ → V ≃ V) (x : V) : ℕ → V
  | 0 => x
  | n+1 => C (n+1) ((C n).symm (path8 C x n))

theorem transport8 {V : Type*} (C : ℕ → V ≃ V) (x : V) (n : ℕ) :
    path8 C x n = C n ((C 0).symm x) := by
  induction n with
  | zero => simp [path8]
  | succ n ih => rw [path8,ih,Equiv.symm_apply_apply]

theorem gainSum8 (μ : ℝ → ℝ) (t : ℕ → ℝ)
    (step : ∀ i, μ (t i + 1) = μ (t (i+1))) (start : μ (t 0) = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, (1-μ (t i+1)+μ (t i))) = n - μ (t n) := by
  induction n with
  | zero => simp [start]
  | succ n ih => rw [Finset.sum_range_succ,ih,step,Nat.cast_succ]; ring

/-- In a near return with error below one, only the zero sheet and the next
sheet are possible. The latter forces a start before phase 47. -/
theorem turn8 (a b z : ℝ) (j : ℤ) (lo : -20 ≤ z-a) (hi : z-a ≤ 445)
    (near : |z-a-400*j| < 1) (cap : b+199 < z → z ≤ b+245) (gap : b ≤ a+200) :
    j = 0 ∨ j = 1 ∧ a+1 < b-145 ∧ b+199 < z := by
  rw [abs_lt] at near
  rcases lt_trichotomy j 0 with neg|zero|pos
  · have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  · exact .inl zero
  · have one : j = 1 := by
      by_contra ne
      have : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      linarith
    subst j
    push_cast at near
    have hit : b+199 < z := by linarith
    exact .inr ⟨rfl,by linarith [cap hit],hit⟩

end Shub
