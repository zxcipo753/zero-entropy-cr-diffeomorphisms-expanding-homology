module
public import Shub.Program
public import Shub.Gain

@[expose] public section
noncomputable section
namespace Shub
open Function
variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J p m : ℕ} {L b ε : ℝ} {B : ℕ → ℕ → E → V} {y : E}
  {T : Finset ℕ} {w : ℕ → ℝ} {code : ℕ → ℕ → V}

/-- Early samples indexed by absolute time u. The first argument of code
is the word length, the second the observed sample. -/
def aligned (J p m : ℕ) (B : ℕ → ℕ → E → V) (y : E) (b : ℝ)
    (T : Finset ℕ) (w : ℕ → ℝ) (code : ℕ → ℕ → V) : Prop :=
  (∀ u ∈ T, u ≤ p ∧ p-u ∈ wedge J m ∧
    B (p-u) (m+1) y = b • w u • code (p-u+(m+1)) u) ∧
  (∀ i ∈ wedge J m, i ∉ T.image (fun u => p-u) → B i (m+1) y = 0) ∧
  ∃ (t : ℕ → ℝ) (z : ℝ), |t (m+1)-z| ≤ 2/5 ∧
    ∀ i j, i ∈ wedge J j → B i (j+1) y ≠ 0 →
      |t (j+1)-z| ≤ 2/5 ∧ (j ≠ m → 1 ≤ |t (j+1)-t (m+1)|)

def blend (T : Finset ℕ) (w : ℕ → ℝ) (code : ℕ → ℕ → V) (q : ℕ) :=
  ∑ u ∈ T, w u • code (q-u) u

theorem shared_code (h : aligned J p m B y b T w code) (q : ℕ) (hq : q = p+(m+1)) :
    prediction J L B y = L⁻¹^m • b • blend T w code q := by
  obtain ⟨hit,off,t,z,late,supp⟩ := h
  unfold prediction
  rw [tsum_eq_single m]
  · rw [row,Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum]
    congr 1
    have sub : T.image (fun u => p-u) ⊆ wedge J m := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      exact (hit u hu).2.1
    rw [← Finset.sum_subset sub off,Finset.sum_image,blend,Finset.smul_sum]
    · refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨le,_,e⟩ := hit u hu
      rw [e,show p-u+(m+1) = q-u by omega]
    · intro i hi j hj e
      have a := (hit i hi).1
      have d := (hit j hj).1
      dsimp at e
      omega
  · intro j hj
    rw [row,Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have e : B i (j+1) y = 0 := by
      by_contra h
      obtain ⟨a,d⟩ := supp i j hi h
      have u := d hj
      rw [one_visit a late (Or.inr u),sub_self,abs_zero] at u
      norm_num at u
    simp [e]

theorem blend_estimate (q : ℕ) (pos : ∀ u ∈ T, 0 ≤ w u) (mass : ∑ u ∈ T, w u = 1)
    (a : V) (close : ∀ u ∈ T, ‖code (q-u) u - a‖ ≤ ε) :
    ‖blend T w code q - a‖ ≤ ε := by
  have e : blend T w code q - a = ∑ u ∈ T, w u • (code (q-u) u - a) := by
    simp only [blend,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,mass,one_smul]
  rw [e]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ u ∈ T, w u * ε := by
      refine Finset.sum_le_sum fun u hu => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos u hu)]
      exact mul_le_mul_of_nonneg_left (close u hu) (pos u hu)
    _ = ε := by rw [← Finset.sum_mul,mass,one_mul]

theorem smoothed_read (hL : 2 ≤ L) {S : V → V} (hs : ∀ x, ‖x‖ ≤ 1/4 → S x = x)
    (c : ℕ) (g : List ℝ) (hc : 50 ≤ c) (hb : g.length ≤ 16)
    (hg : ∀ u ∈ g, |u| ≤ L) (hw : c+g.length ∈ wedge J (m+1))
    (x a : V) (hx : ‖x‖ ≤ 1) (h0 : 0 ≤ b) (h1 : b ≤ 1)
    (pos : ∀ u ∈ T, 0 ≤ w u) (mass : ∑ u ∈ T, w u = 1)
    (q : ℕ) (hq : q = p+(m+2)) (small : ∀ u ∈ T, ‖code (q-u) u‖ ≤ 1/32)
    (close : ∀ u ∈ T, ‖code (q-u) u - a‖ ≤ ε) {z : E}
    (first : aligned J p (m+1) B y b T w code)
    (second : aligned J (p+1) m B z (1-b) T w code) :
    ‖(step S L)^[m] (step S L (old S L J c g x + prediction J L B y) +
      prediction J L B z) - a‖ ≤ L⁻¹^10 + ε := by
  have size : ‖blend T w code q‖ ≤ 1/32 := by
    simpa using blend_estimate (code := code) (ε := 1/32) q pos mass 0 (by simpa using small)
  rw [shared_code first q hq,shared_code second q (by omega)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (blend T w code q) _).trans
    (add_le_add (two_writes hL hs m _ _ (old_bound hL hs J c g (m+1) hc hb hg
      (Finset.mem_filter.mp hw).2 x hx) size b h0 h1) (blend_estimate q pos mass a close))

end Shub
