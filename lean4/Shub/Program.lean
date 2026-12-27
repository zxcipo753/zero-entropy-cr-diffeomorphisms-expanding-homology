module
public import Shub.Clock

@[expose] public section
noncomputable section
namespace Shub
open Function

def weight (σ : ℝ → ℝ) (x : ℝ) := σ (2*(x+3/4)) - σ (2*(x-1/4))

theorem translate_pair (σ : ℝ → ℝ) (lo : ∀ x ≤ 0, σ x = 0) (hi : ∀ x ≥ 1, σ x = 1)
    (x : ℝ) (a : -3/4 ≤ x) (b : x ≤ 1/4) :
    weight σ x + weight σ (x+1) = 1 := by
  unfold weight
  rw [lo _ (by linarith : 2*(x-1/4) ≤ 0), hi _ (by linarith : 1 ≤ 2*(x+1+3/4)),
    show x+1-1/4 = x+3/4 by ring]
  ring

theorem label_transport {Y : Type*} (P : Y → Y) (θ : Y) (u p q : ℕ)
    (hu : u ≤ p) (hp : p ≤ q) :
    P^[p-u+(q-p)] (P^[u] θ) = P^[q] θ := by
  rw [← iterate_add_apply, show p-u+(q-p)+u = q by omega]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ}

/-- A lifted observation row. Coherence is required only at nonzero early weights. -/
def sampled {E : Type*} (J m : ℕ) (B : ℕ → ℕ → E → V) (x : E)
    (a : ℕ → ℝ) (b : ℝ) (v : V) : Prop :=
  (∀ i j, i ∈ wedge J j → j ≠ m → B i (j+1) x = 0) ∧
  (∀ i ∈ wedge J m, B i (m+1) x = a i • b • v) ∧
  ∑ i ∈ wedge J m, a i = 1

theorem weighted_prediction {E : Type*} {J m : ℕ} {B : ℕ → ℕ → E → V} {x : E}
    {a : ℕ → ℝ} {b : ℝ} {v : V} (h : sampled J m B x a b v) :
    prediction J L B x = L⁻¹^m • b • v := by
  unfold prediction
  rw [tsum_eq_single m]
  · rw [row, Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum, Finset.sum_congr rfl h.2.1, ← Finset.sum_smul, h.2.2, one_smul]
  · intro j hj
    rw [row, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by simp [h.1 i j hi hj]

theorem programmed_read {E : Type*} {S : V → V} (hL : 2 ≤ L)
    (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (J c : ℕ) (g : List ℝ) (m : ℕ) (hc : 50 ≤ c) (hb : g.length ≤ 16)
    (hg : ∀ a ∈ g, |a| ≤ L) (hw : c+g.length ∈ wedge J (m+1))
    (x v : V) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1/32)
    (B : ℕ → ℕ → E → V) (y z : E) (a a' : ℕ → ℝ) (b : ℝ)
    (h0 : 0 ≤ b) (h1 : b ≤ 1)
    (first : sampled J (m+1) B y a b v) (second : sampled J m B z a' (1-b) v) :
    ‖(step S L)^[m] (step S L (old S L J c g x + prediction J L B y) +
      prediction J L B z) - v‖ ≤ L⁻¹^10 := by
  rw [weighted_prediction first, weighted_prediction second]
  exact two_writes hL hs m _ v (old_bound hL hs J c g (m+1) hc hb hg
    (Finset.mem_filter.mp hw).2 x hx) hv b h0 h1

/-- The scalar windows, before discounting, and the transported code. -/
def terms {E Y : Type*} (α : ℕ → E → ℝ) (β : E → ℝ) (ζ : ℕ → E → ℝ)
    (P : Y → Y) (c : Y → V) (θ : ℕ → E → Y) (i j : ℕ) (x : E) : V :=
  ζ j x • α i x • β x • c (P^[i+j] (θ i x))

theorem sample_from_windows {E Y : Type*} (α : ℕ → E → ℝ) (β : E → ℝ) (ζ : ℕ → E → ℝ)
    (P : Y → Y) (c : Y → V) (θ : ℕ → E → Y) (J m p : ℕ) (x : E) (seed : Y)
    (late : ζ (m+1) x = 1) (time : ℕ → ℝ) (a : ℝ)
    (supp : ∀ j, ζ j x ≠ 0 → |time j-a| ≤ 2/5)
    (sep : ∀ i j, i ≠ j → ζ i x ≠ 0 → ζ j x ≠ 0 → 1 ≤ |time i-time j|)
    (early : ∀ i ∈ wedge J m, α i x ≠ 0 → i ≤ p ∧ θ i x = P^[p-i] seed)
    (mass : ∑ i ∈ wedge J m, α i x = 1) :
    sampled J m (terms α β ζ P c θ) x (fun i => α i x) (β x) (c (P^[p+(m+1)] seed)) := by
  refine ⟨?_, ?_, mass⟩
  · intro i j _ e
    have z : ζ (j+1) x = 0 := by
      by_contra hz
      have hm : ζ (m+1) x ≠ 0 := by rw [late]; norm_num
      have u := sep _ _ (fun eq => e (Nat.succ.inj eq)) hz hm
      rw [one_visit (supp _ hz) (supp _ hm) (Or.inr u), sub_self, abs_zero] at u
      norm_num at u
    simp [terms,z]
  · intro i hi
    by_cases h : α i x = 0
    · simp [terms,h]
    obtain ⟨le,eq⟩ := early i hi h
    rw [terms,late,one_smul,eq,← iterate_add_apply,show i+(m+1)+(p-i) = p+(m+1) by omega]

end Shub
