module
public import Shub.Base
public import Shub.Register

@[expose] public section
noncomputable section
namespace Shub

/-- Time k spans the second slow interval, starting with the sample at or
above 120 and ending at the first sample at or above 140. -/
theorem dilation_wait (N k : ℕ) (t : ℕ → ℝ) (d : ℕ → ℝ)
    (entry : 1 ≤ 2^N * d 0)
    (dilate : ∀ j < k, d (j+1) = min 1 (2 * d j))
    (start : 120 ≤ t 0) (stop : t k ≤ 141)
    (mono : ∀ j < k, t j ≤ t (j+1))
    (free : ∀ j < k, (1 ≤ d j) → t (j+1) = t j + 1) :
    k ≤ N + 21 := by
  have growth (j : ℕ) (hj : j ≤ k) :
      min 1 (2^j * d 0) ≤ d j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [dilate j hj, pow_succ', mul_assoc]
      apply le_min (min_le_left _ _)
      specialize ih (by omega)
      rcases le_total 1 (2^j * d 0) with h | h
      · rw [min_eq_left h] at ih
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h] at ih
        exact (min_le_right _ _).trans (by linarith)
  have lower (j : ℕ) (hj : j ≤ k) : 120 + (j : ℝ) - N ≤ t j ∧ 120 ≤ t j := by
    induction j with
    | zero => simp; constructor <;> linarith
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have c := mono j hj
      push_cast
      refine ⟨?_, b.trans c⟩
      by_cases h : N ≤ j
      · have all : 1 ≤ d j := by
          apply le_trans _ (growth j (by omega))
          have h0 : 0 ≤ d 0 := by
            by_contra! hh
            linarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < 2^N by positivity) hh, entry]
          exact le_min le_rfl ((entry).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) h) h0))
        linarith [free j hj all]
      · have : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.lt_of_not_ge h
        linarith
  have : (k : ℝ) ≤ N + 21 := by linarith [(lower k le_rfl).1]
  exact_mod_cast this

/-- Rescale the positive displacement by 2^n to avoid negative exponents. -/
theorem crossing_wait (D n m s : ℕ) (u : ℕ → ℝ)
    (hs : s ≤ m) (init : u 0 = 0) (hit : 1 ≤ u s)
    (inc : ∀ j < s, 2^n * u (j+1) ≤ 3/2 * (2^n * u j) + 2^(D*(m+2)+55)) :
    n ≤ (D+1)*m + 2*D + 56 := by
  let E : ℝ := 2^(D*(m+2)+55)
  have he : 0 < E := by unfold E; positivity
  have bound (j : ℕ) (hj : j ≤ s) : 2^n * u j ≤ 2^(j+1)*E := by
    induction j with
    | zero => rw [init, mul_zero]; positivity
    | succ j ih =>
      apply (inc j hj).trans
      change 3/2 * (2^n * u j) + E ≤ _
      rw [pow_succ (2 : ℝ) (j+1)]
      have h : 2 * E ≤ 2^(j+1)*E :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) he.le
      linarith [ih (by omega)]
  have a : (2 : ℝ)^n ≤ 2^(s+1)*E :=
    (le_mul_of_one_le_right (by positivity) hit).trans (bound s le_rfl)
  unfold E at a
  rw [← pow_add] at a
  have b := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp a
  nlinarith

theorem comparison (D n m : ℕ) (hd : 10 ≤ D) (hn : 1 ≤ n)
    (k : ℕ) (outside : m+1 ≤ k+70) (t : ℕ → ℝ) (d : ℕ → ℝ)
    (entry : 1 ≤ 2^(D*(n+40)) * d 0)
    (dilate : ∀ j < k, d (j+1) = min 1 (2 * d j))
    (start : 120 ≤ t 0) (stop : t k ≤ 141)
    (mono : ∀ j < k, t j ≤ t (j+1))
    (free : ∀ j < k, (1 ≤ d j) → t (j+1) = t j + 1)
    (slow : 100 < n → ∃ s ≤ m+1, ∃ u : ℕ → ℝ, u 0 = 0 ∧ 1 ≤ u s ∧
      ∀ j < s, 2^n * u (j+1) ≤ 3/2 * (2^n * u j) + 2^(D*(m+1+2)+55)) :
    n ∈ wedge (200*D) m := by
  have h := dilation_wait _ _ t d entry dilate start stop mono free
  rw [wedge, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hn, ?_⟩, by nlinarith⟩
  by_cases a : 100 < n
  · obtain ⟨s, hs, u, hi, hu, hj⟩ := slow a
    nlinarith [crossing_wait D n (m+1) s u hs hi hu hj]
  · nlinarith

def offset (b : Bool) : ℝ := if b then 1/4 else -1/4

theorem plateau (x : ℝ) : ∃ b : Bool, ∃ k : ℤ, |x+k-offset b| ≤ 13/50 := by
  have a := Int.floor_le (x+1/2)
  have h := Int.lt_floor_add_one (x+1/2)
  by_cases e : x - ⌊x+1/2⌋ ≤ (0:ℝ)
  · refine ⟨false, -⌊x+1/2⌋, ?_⟩
    norm_num [offset, abs_le]
    constructor <;> linarith
  · refine ⟨true, -⌊x+1/2⌋, ?_⟩
    norm_num [offset, abs_le]
    constructor <;> linarith

theorem one_visit {x y a : ℝ} (hx : |x-a| ≤ 2/5) (hy : |y-a| ≤ 2/5)
    (sep : x = y ∨ 1 ≤ |x-y|) : x = y := by
  rcases sep with h | h
  · exact h
  rw [abs_le] at hx hy
  rcases le_abs.mp h with h | h <;> linarith

end Shub
