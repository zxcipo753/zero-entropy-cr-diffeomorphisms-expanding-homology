module
public import Shub.Coding

@[expose] public section
noncomputable section
namespace Shub
open Set Function MeasureTheory Dynamics

theorem lyapunov_trap {X : Type} [TopologicalSpace X] {f : X → X} (hf : Continuous f)
    (u : X → ℝ) (hu : Continuous u) (lo : ∀ x, 0 ≤ u x) (hi : ∀ x, u x ≤ 1)
    (dec : ∀ x, u (f x) ≤ u x) (strict : ∀ x, u (f x) = u x → f x = x) :
    trapping f univ := by
  let D := fun x => u x - u (f x)
  refine ⟨mapsTo_univ _ _, X, Unit, D, u, id, fun _ => 0, fun _ _ => (),
    fun _ _ => 0, fun _ _ => id, hu.sub (hu.comp hf), continuous_const,
    fun _ => continuous_const, fun _ _ => monotone_id, ?_,
    fun x _ => sub_nonneg.mpr (dec x), ?_, ?_⟩
  · intro x _ y _ e
    exact congrArg (fun a => a.2.1) e
  · intro x _ n
    have h : ∑ j ∈ Finset.range n, D (f^[j] x) = u x - u (f^[n] x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih,iterate_succ_apply']
        unfold D
        ring
    rw [h]
    linarith [hi x,lo (f^[n] x)]
  · intro x _ h
    have e := strict x (sub_eq_zero.mp h).symm
    simp [e]

abbrev Segment := Icc (0:ℝ) 1

def squareHomeo : Segment ≃ₜ Segment where
  toFun x := ⟨x.val^2, sq_nonneg _, pow_le_one₀ x.property.1 x.property.2⟩
  invFun x := ⟨Real.sqrt x.val,Real.sqrt_nonneg _, Real.sqrt_le_one.mpr x.property.2⟩
  left_inv x := Subtype.ext (Real.sqrt_sq x.property.1)
  right_inv x := Subtype.ext (Real.sq_sqrt x.property.1)
  continuous_toFun := (continuous_subtype_val.pow 2).subtype_mk _
  continuous_invFun := (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _

theorem moving_trap :
    (∃ x, squareHomeo x ≠ x) ∧ trapping squareHomeo univ ∧ trapping squareHomeo.symm univ ∧
    fixedMass squareHomeo ∧ coverEntropy squareHomeo univ = 0 := by
  have dec (x : Segment) : (squareHomeo x).val ≤ x.val := by
    change x.val^2 ≤ x.val
    nlinarith [x.property.1,x.property.2]
  have plus := lyapunov_trap squareHomeo.continuous Subtype.val continuous_subtype_val
    (fun x => x.property.1) (fun x => x.property.2) dec (fun _ e => Subtype.ext e)
  have minus : trapping squareHomeo.symm univ := by
    apply lyapunov_trap squareHomeo.symm.continuous (fun x => 1-x.val)
      (continuous_const.sub continuous_subtype_val) (fun x => sub_nonneg.mpr x.property.2)
      (fun x => sub_le_self _ x.property.1)
    · intro x
      have h := dec (squareHomeo.symm x)
      rw [Homeomorph.apply_symm_apply] at h
      exact sub_le_sub_left h _
    · exact fun _ e => Subtype.ext (sub_right_injective e)
  have pin : fixedMass squareHomeo := fun μ _ h =>
    (pin_half h plus).mono (fun x e => e (mem_univ x))
  refine ⟨⟨⟨1/2,by norm_num⟩,?_⟩,plus,minus,pin,global_zero squareHomeo.continuous pin⟩
  intro eq
  have h := congrArg Subtype.val eq
  norm_num [squareHomeo] at h

end Shub
