module
public import Shub.Coding
public import Shub.Gain

@[expose] public section
noncomputable section
namespace Shub
open Filter Set Function MeasureTheory Dynamics
open scoped Topology

variable {X : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] {f : X → X}

/-- The fibres need not have a common trivialization. -/
def transport (f : X → X) (D : ∀ x, E x →L[ℝ] E (f x)) :
    (n : ℕ) → ∀ x, E x →L[ℝ] E (f^[n] x)
  | 0, x => ContinuousLinearMap.id ℝ (E x)
  | n+1, x => (transport f D n (f x)).comp (D x)

def rate (f : X → X) (D : ∀ x, E x →L[ℝ] E (f x)) (n : ℕ) :=
  Real.log (sSup (range (fun x => ‖transport f D n x‖))) / n

variable {D : ∀ x, E x →L[ℝ] E (f x)} {M : ℝ}

theorem product_bound (pos : ∀ x, 0 < ‖D x‖) (n : ℕ) (x : X) :
    ‖transport f D n x‖ ≤ Real.exp (birkhoffSum f (fun y => Real.log ‖D y‖) n x) := by
  induction n generalizing x with
  | zero =>
    rw [transport,birkhoffSum_zero_apply,Real.exp_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [transport,birkhoffSum_succ_apply',Real.exp_add,Real.exp_log (pos x),mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right (ih (f x)) (pos x).le)

theorem register_line (p : X) (fix : f p = p) (v : ∀ x, E x) (unit : ‖v p‖ = 1)
    (line : D p (v p) = M • v (f p)) (hm : 0 < M) (n : ℕ) :
    M^n ≤ ‖transport f D n p‖ := by
  have eq : transport f D n p (v p) = M^n • v (f^[n] p) := by
    induction n with
    | zero =>
      change v p = M^0 • v p
      rw [pow_zero,one_smul]
    | succ n ih =>
      change transport f D n (f p) (D p (v p)) = M^(n+1) • v (f^[n] (f p))
      rw [line,map_smul,pow_succ',← smul_smul,fix,ih]
  have h := (transport f D n p).le_opNorm (v p)
  rwa [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hm n),
    show ‖v (f^[n] p)‖ = 1 by rw [iterate_fixed fix,unit],unit,mul_one,mul_one] at h

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def stallData (f : X → X) (D : ∀ x, E x →L[ℝ] E (f x)) (L : ℝ) (J : ℕ) : Prop :=
  Continuous (fun x => ‖D x‖) ∧ (∀ x, 0 < ‖D x‖) ∧
  (∀ x, f x = x → ‖D x‖ ≤ max (L^(4*J+100)) ((1+256*L^2)/L)) ∧
  ∃ (p : X) (v : ∀ x, E x), f p = p ∧ ‖v p‖ = 1 ∧ D p (v p) = L^(4*J+100) • v (f p)

theorem rate_limit (hf : Continuous f) (pin : fixedMass f) {J : ℕ} {L : ℝ}
    (hl : 2 ≤ L) (data : stallData f D L J) :
    Tendsto (rate f D) atTop (𝓝 (Real.log (L^(4*J+100)))) := by
  obtain ⟨cont,pos,bound,p,v,fix,unit,line⟩ := data
  let M := L^(4*J+100)
  have lp : 0 < L := by linarith
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨u,w,z⟩ := stalled_inverse hl J
  have hb (x : X) (h : f x = x) : Real.log ‖D x‖ ≤ Real.log M :=
    Real.log_le_log (pos x) ((bound x h).trans (max_le le_rfl (u.trans (w.trans z))))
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

variable [Nonempty X]

theorem double_rates (F : X ≃ᵐ X) (hf : Continuous F) (hi : Continuous F.symm)
    (P N : Set X) (cover : P ∪ N = univ) (plus : trapping F P) (minus : trapping F.symm N)
    (A : ∀ x, E x →L[ℝ] E (F x)) (B : ∀ x, E x →L[ℝ] E (F.symm x))
    {J : ℕ} {L : ℝ} (hl : 2 ≤ L) (da : stallData F A L J) (db : stallData F.symm B L J) :
    fixedMass F ∧ coverEntropy F univ = 0 ∧
      Tendsto (rate F A) atTop (𝓝 (Real.log (L^(4*J+100)))) ∧
      Tendsto (rate F.symm B) atTop (𝓝 (Real.log (L^(4*J+100)))) := by
  have pin : fixedMass F := fun μ _ h => pin_double F.toEquiv h
    (MeasurePreserving.symm F h) P N cover plus minus
  have rev : fixedMass F.symm := by
    intro μ hμ h
    filter_upwards [pin μ hμ (MeasurePreserving.symm F.symm h)] with x hx
    exact F.symm_apply_eq.mpr hx.symm
  exact ⟨pin,global_zero hf pin,rate_limit hf pin hl da,rate_limit hi rev hl db⟩

end Shub
