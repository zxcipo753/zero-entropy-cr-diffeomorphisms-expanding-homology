module
public import Shub.HolderSeries
public import Shub.V2Register

@[expose] public section
noncomputable section
namespace Shub
open Function
variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J p m : ℕ} {L b ε : ℝ} {B : ℕ → ℕ → E → V} {y : E}
  {T : Finset ℕ} {w : ℕ → ℝ} {code : ℕ → ℕ → V}

/-- A monotone step with unit increment at the left edge excludes repeat visits.
The estimate also applies when the clock decreases inside a later wait. -/
theorem window_unique (t : ℕ → ℝ) (z : ℝ)
    (advance : ∀ i, z-2/5 ≤ t i → z+3/5 ≤ t (i+1))
    {m j : ℕ} (a : |t m-z| ≤ 2/5) (b : |t j-z| ≤ 2/5) : m = j := by
  have after (i k : ℕ) (hi : |t i-z| ≤ 2/5) (lt : i < k) : z+3/5 ≤ t k := by
    induction k, lt using Nat.le_induction with
    | base => exact advance i (by linarith [(abs_le.mp hi).1])
    | succ n _ ih => exact advance n (by linarith)
  rcases lt_trichotomy m j with h|h|h
  · linarith [after m j a h,(abs_le.mp b).2]
  · exact h
  · linarith [after j m b h,(abs_le.mp a).2]

variable {clock : E → ℝ} {next : E → E} {center : ℝ}

def stripAligned (clock : E → ℝ) (next : E → E) (center : ℝ) (J p m : ℕ) (B : ℕ → ℕ → E → V) (y : E) (b : ℝ)
    (T : Finset ℕ) (w : ℕ → ℝ) (code : ℕ → ℕ → V) : Prop :=
  (∀ u ∈ T, u ≤ p ∧ p-u ∈ strip J m ∧
    B (p-u) (m+1) y = b • w u • code (p-u+(m+1)) u) ∧
  (∀ i ∈ strip J m, i ∉ T.image (fun u => p-u) → B i (m+1) y = 0) ∧
  |clock (next^[m+1] y)-center| ≤ 2/5 ∧
  (∀ x, center-2/5 ≤ clock x → center+3/5 ≤ clock (next x)) ∧
  ∀ x i j, B i (j+1) x ≠ 0 → |clock (next^[j+1] x)-center| ≤ 2/5

theorem sharp_code (h : stripAligned clock next center J p m B y b T w code) (q : ℕ) (hq : q = p+(m+1)) :
    (∑' i, sharpRow J L B i y) = L⁻¹^m • b • blend T w code q := by
  obtain ⟨hit,off,late,advance,supp⟩ := h
  rw [tsum_eq_single m]
  · rw [sharpRow,Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum]
    congr 1
    have sub : T.image (fun u => p-u) ⊆ strip J m := by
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
    rw [sharpRow,Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : B i (j+1) y = 0 := by
      by_contra h
      apply hj
      apply Nat.succ.inj
      exact window_unique (fun n => clock (next^[n] y)) center
        (fun n hn => by rw [iterate_succ_apply']; exact advance _ hn)
        (supp y i j h) late
    simp [e]

theorem sharp_read {S : V → V} (hs : ∀ x, ‖x‖ ≤ 1/4 → S x = x)
    {H η s : ℝ} (hh : 1 ≤ H) (he : 0 < η) (ht : 1 ≤ s)
    (a : List (ℝ × Bool)) (g : List ℝ)
    (ha : ∀ d ∈ a, |d.1| ≤ (star H η ^ s)⁻¹^(if d.2 then 12 else 2 : ℕ))
    (dip : 26 ≤ (a.filter Prod.snd).length)
    (hg : ∀ d ∈ g, |d| ≤ star H η ^ s) (len : g.length ≤ 16)
    (pair : a.length+g.length ∈ strip J (m+1))
    (x K : V) (hx : ‖x‖ ≤ 1) (hK : ‖K‖ ≤ 1/32)
    (h0 : 0 ≤ b) (h1 : b ≤ 1) (mass : ∑ u ∈ T, w u = 1)
    (q : ℕ) (hq : q = p+(m+2)) (exactLabel : ∀ u ∈ T, code (q-u) u = K) {z : E}
    (first : stripAligned clock next center J p (m+1) B y b T w code)
    (second : stripAligned clock next center J (p+1) m B z (1-b) T w code) :
    let G := star H η ^ s
    let oldData := step S G (g.foldl (fun u d => step S d u) (contract S a x))
    let U := fun t => ∑' i, sharpRow J G B i t
    ‖(step S G)^[m] (step S G (oldData + U y) + U z) - K‖ ≤ G⁻¹^10 ∧ G⁻¹^10 < η := by
  obtain ⟨hL,small,_⟩ := star_gain hh he ht
  have e : blend T w code q = K := by
    unfold blend
    rw [Finset.sum_congr rfl (show ∀ u ∈ T, w u • code (q-u) u = w u • K
      from fun u hu => by rw [exactLabel u hu]),← Finset.sum_smul,mass,one_smul]
  refine ⟨?_,small⟩
  dsimp only
  rw [sharp_code first q hq,sharp_code second q (by omega),e]
  exact (v2_delivery (by linarith : 2 ≤ star H η ^ s) hs a g m ha dip hg len
    ((strip_iff _ _ _).mp pair).2.2 x K hx hK b h0 h1).2

open scoped ContDiff

theorem prediction_regular [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace V] {W R η : ℝ} {f g : E → E}
    {u : ℕ → E × E × E → V} {C : ℕ → ℝ}
    (hr : 1 < R) (hw : 1 ≤ W) (he : 0 < η) (hp : StepBounds R f) (hf : StepBounds R g)
    (hc : SampleBounds W C u) (D k : ℕ) (hk : 1 ≤ k) (α : ℝ) (ha : 0 ≤ α) (hb : α < 1) :
    let G := star (W*R) η ^ ((k:ℝ)+α)
    let U := fun t => ∑' i, sharpRow D G (channel f g u) i t
    ContDiff ℝ k U ∧ (0 < α → ∃ K : ℝ, 0 ≤ K ∧ ∀ x y,
      ‖iteratedFDeriv ℝ k U x - iteratedFDeriv ℝ k U y‖ ≤ K * ‖x-y‖^α) := by
  obtain ⟨A,a,j⟩ := from_history D (k+1) hr hw hp hf hc
  have smooth : ∀ n m, ContDiff ℝ ∞ (channel f g u n m) :=
    fun n m => (hc.1 _).comp (history_smooth hp.1 hf.1 n m)
  have h := one_le_mul_of_one_le_of_one_le hw hr.le
  have t : 1 ≤ (k:ℝ)+α := by linarith [show 1 ≤ (k:ℝ) by exact_mod_cast hk]
  exact ⟨(strip_regular h he t (show (k:ℝ) ≤ k+α by linarith) a smooth
    (D := D) (fun i hi => j i (by omega))).1,fun pa => (strip_holder hk h he pa hb a smooth j).2⟩

end Shub
