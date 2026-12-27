module
public import Shub.Entropy8
public import Shub.Index8

@[expose] public section
noncomputable section
namespace Shub
open Filter Dynamics Set
open scoped Topology
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {f : X → X}
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  {D : ∀ x, E x →L[ℝ] E (f x)}

/-- Adapted norms at fixed points suffice. No norm bound is required away from them. -/
theorem axisLimit8 (hf : Continuous f) (fixed : ∀ x ∈ omegaSet f, f x = x)
    (cont : Continuous (fun x => ‖D x‖)) (pos : ∀ x, 0 < ‖D x‖)
    {M : ℝ} (hm : 0 < M) (bound : ∀ x, f x = x → ‖D x‖ ≤ M)
    (p : X) (fix : f p = p) (v : ∀ x, E x) (unit : ‖v p‖ = 1)
    (line : D p (v p) = M • v (f p)) :
    Tendsto (rate f D) atTop (𝓝 (Real.log M)) := by
  have pin := supported_returns fixed
  have hb (x : X) (h : f x = x) : Real.log ‖D x‖ ≤ Real.log M :=
    Real.log_le_log (pos x) (bound x h)
  have est (a : ℝ) (ha : Real.log M < a) :
      ∀ᶠ n : ℕ in atTop, Real.log M ≤ rate f D n ∧ rate f D n ≤ a := by
    filter_upwards [uniform_average hf pin (cont.log (fun x => (pos x).ne')) hb ha,
      eventually_gt_atTop 0] with n hn hpos
    have np : (0:ℝ) < n := by exact_mod_cast hpos
    let s := range (fun x => ‖transport f D n x‖)
    have upper : Real.exp (n*a) ∈ upperBounds s := by
      rintro _ ⟨x,rfl⟩
      exact (product_bound pos n x).trans (Real.exp_le_exp.mpr (hn x))
    have mem : ‖transport f D n p‖ ∈ s := mem_range_self _
    have lo := (register_line p fix v unit line hm n).trans (le_csSup ⟨_,upper⟩ mem)
    have a₁ := Real.log_le_log (pow_pos hm n) lo
    have a₂ := Real.log_le_log ((pow_pos hm n).trans_le lo) (csSup_le ⟨_,mem⟩ upper)
    rw [Real.log_pow] at a₁
    rw [Real.log_exp] at a₂
    exact ⟨(le_div_iff₀ np).mpr (by rw [mul_comm]; exact a₁),
      (div_le_iff₀ np).mpr (by rw [mul_comm]; exact a₂)⟩
  apply tendsto_order.mpr
  constructor
  · intro b h
    filter_upwards [est _ (lt_add_one (Real.log M))] with n hn
    exact h.trans_le hn.1
  · intro b h
    obtain ⟨a,ha,ha'⟩ := exists_between h
    filter_upwards [est a ha] with n hn
    exact hn.2.trans_lt ha'

/-- Apply to either time direction with its own fixed-point coordinates.
Only the specified south point is needed for the lower bound. -/
theorem growth8 (hf : Continuous f) (fixed : ∀ x ∈ omegaSet f, f x = x)
    (cont : Continuous (fun x => ‖D x‖)) (pos : ∀ x, 0 < ‖D x‖)
    (rev : Bool) (r : ℕ) (hr : 1 ≤ r) (G : ℝ) (hg : 4 < G)
    (frame : ∀ x, E x ≃ₗᵢ[ℝ] (Fin 8 → ℝ)) (label : X → Points8)
    (diag : ∀ x, f x = x → ∀ v i,
      frame (f x) (D x v) i = mult8 (G^r) rev (label x) i * frame x v i)
    (p : X) (fp : f p = p) (south : label p = .inl (!rev,false,false,0)) :
    0 < 8 * Real.log G ∧
    Tendsto (rate f D) atTop (𝓝 (8 * Real.log G * r)) := by
  have h : 4 < G^r := hg.trans_le (le_self_pow₀ (by linarith) (by omega))
  have m : 0 < (G^r)^8 := pow_pos (by linarith) _
  have b (x : X) (hx : f x = x) : ‖D x‖ ≤ (G^r)^8 := by
    apply (D x).opNorm_le_bound m.le
    intro v
    rw [← (frame (f x)).norm_map]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg m.le (norm_nonneg _))).mpr
    intro i
    obtain ⟨a,c,_⟩ := multBounds8 h rev (label x) i
    rw [diag x hx,norm_mul,Real.norm_eq_abs,abs_of_pos a]
    exact mul_le_mul c ((norm_le_pi_norm (frame x v) i).trans_eq ((frame x).norm_map v))
      (norm_nonneg _) m.le
  let v := fun x => (frame x).symm (Pi.single 5 1)
  have u : ‖v p‖ = 1 := by simp [v,Pi.norm_single]
  have line : D p (v p) = (G^r)^8 • v (f p) := by
    apply (frame (f p)).injective
    rw [map_smul]
    funext i
    rw [diag p fp,south]
    by_cases eq : i = 5
    · subst i
      have a : mult8 (G^r) rev (.inl (!rev,false,false,0)) 5 = (G^r)^8 := by cases rev <;> rfl
      simp [a,v]
    · simp [v,eq]
  have lim := axisLimit8 hf fixed cont pos m b p fp v u line
  rw [Real.log_pow,Real.log_pow] at lim
  have a : 0 < Real.log G := Real.log_pos (by linarith)
  refine ⟨by positivity,?_⟩
  convert lim using 2
  push_cast
  ring

end Shub
