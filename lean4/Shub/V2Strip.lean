module
public import Shub.Clock
public import Shub.Companion

@[expose] public section
noncomputable section
namespace Shub

def strip (D m : ℕ) := (Finset.Icc 1 (m+D+201)).filter
  (fun n => 2*n ≤ m+1+(D+200) ∧ m+1 ≤ 2*n+171)

theorem strip_iff (D n m : ℕ) : n ∈ strip D m ↔
    1 ≤ n ∧ 2*n ≤ m+1+(D+200) ∧ m+1 ≤ 2*n+171 := by
  simp only [strip, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem strip_width (D m : ℕ) : (strip D m).card ≤ (D+200+171)/2+1 := by
  have h : strip D m ⊆ Finset.Icc ((m+2-171)/2) ((m+1+(D+200))/2) := by
    intro i hi
    rw [strip_iff] at hi
    rw [Finset.mem_Icc]
    omega
  refine (Finset.card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem sharp_delay (D n m k : ℕ) (hn : 1 ≤ n) (outside : m+1 ≤ k+70)
    (t d : ℕ → ℝ) (entry : 1 ≤ 2^(2*(n+40)) * d 0)
    (dilate : ∀ j < k, d (j+1) = min 1 (2 * d j))
    (start : 120 ≤ t 0) (stop : t k ≤ 141)
    (mono : ∀ j < k, t j ≤ t (j+1))
    (free : ∀ j < k, (1 ≤ d j) → t (j+1) = t j + 1)
    (slow : 100 < n → ∃ s ≤ m+1, ∃ u : ℕ → ℝ,
      2^(2*n) * u 0 ≤ 2^(D+110) ∧ 1/2 < u s ∧
      ∀ j < s, u (j+1) ≤ 2 * u j) : n ∈ strip D m := by
  have upper := dilation_wait _ _ t d entry dilate start stop mono free
  rw [strip_iff]
  refine ⟨hn,?_,by omega⟩
  by_cases a : 100 < n
  · obtain ⟨s,hs,u,init,hit,inc⟩ := slow a
    have growth (i : ℕ) (hi : i ≤ s) : 2^(2*n) * u i ≤ 2^(D+110+i) := by
      induction i with
      | zero => exact init
      | succ i ih =>
        rw [← Nat.add_assoc, pow_succ]
        have b := mul_le_mul_of_nonneg_left (inc i hi) (show (0:ℝ) ≤ 2^(2*n) by positivity)
        linarith [ih (by omega)]
    have h : (2:ℝ)^(2*n) < 2^(D+110+s+1) := by
      rw [pow_succ]
      linarith [growth s le_rfl, mul_lt_mul_of_pos_left hit
        (show (0:ℝ) < 2^(2*n) by positivity)]
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h
    omega
  · omega

def star (H η : ℝ) := 257 + 2 * H^(3/2:ℝ) + η^(-1/10:ℝ)

theorem star_gain {H η s : ℝ} (hh : 1 ≤ H) (he : 0 < η) (hs : 1 ≤ s) :
    257 < star H η ^ s ∧ (star H η ^ s)⁻¹^10 < η ∧
    H^(3*s/2) / star H η ^ s < (1/2:ℝ)^s ∧
    Real.log ((star H η ^ s)^2) = (2 * Real.log (star H η))*s := by
  have h : 0 < H := by linarith
  have p := Real.rpow_pos_of_pos h (3/2)
  have q := Real.rpow_pos_of_pos he (-1/10)
  have a : 257 < star H η := by unfold star; linarith
  have l : 0 < star H η := by linarith
  have u : star H η ≤ star H η ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ star H η by linarith) hs
  refine ⟨a.trans_le u, ?_, ?_, ?_⟩
  · have eq : (η^(-1/10:ℝ))^10 = η⁻¹ := by
      rw [← Real.rpow_mul_natCast he.le, show (-1/10:ℝ)*↑(10:ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [inv_pow,inv_lt_comm₀ (by positivity) he,← eq]
    exact pow_lt_pow_left₀ (lt_of_lt_of_le (by unfold star; linarith) u) q.le (by decide)
  · rw [show 3*s/2 = 3/2*s by ring, Real.rpow_mul h.le, ← Real.div_rpow p.le l.le]
    apply Real.rpow_lt_rpow (by positivity) _ (by linarith)
    rw [div_lt_iff₀ l]
    unfold star
    linarith
  · rw [Real.log_pow, Real.log_rpow l]
    push_cast
    ring

end Shub
