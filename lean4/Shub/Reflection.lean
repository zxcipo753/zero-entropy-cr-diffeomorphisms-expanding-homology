module
public import Shub.Base
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace Shub
open Set
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def halfSpace (E : Type*) (pos : Bool) : Set (E × ℝ) :=
  if pos then {x | 0 ≤ x.2} else {x | x.2 ≤ 0}

def reflect (a : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod ((-a) • ContinuousLinearMap.snd ℝ E ℝ)

theorem reflect_apply (a : ℝ) (x : E × ℝ) : reflect a x = (x.1, -a*x.2) := rfl

theorem reflected (a : ℝ) (ha : 0 ≤ a) :
    MapsTo (reflect a) (halfSpace E false) (halfSpace E true) := by
  intro x h
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) h

def extend (v : E × ℝ → V) (x : E × ℝ) : V :=
  if 0 ≤ x.2 then v x else (3:ℝ) • v (reflect 1 x) - (2:ℝ) • v (reflect 2 x)

set_option maxHeartbeats 700000 in
theorem reflection_C1 (v : E × ℝ → V) (d : E × ℝ → (E × ℝ →L[ℝ] V))
    (hv : ∀ x ∈ halfSpace E true, HasFDerivWithinAt v (d x) (halfSpace E true) x)
    (hd : ContinuousOn d (halfSpace E true)) :
    ContDiff ℝ 1 (extend v) := by
  let g (x : E × ℝ) := (3:ℝ) • (d (reflect 1 x)).comp (reflect 1) -
    (2:ℝ) • (d (reflect 2 x)).comp (reflect 2)
  let D (x : E × ℝ) := if 0 ≤ x.2 then d x else g x
  have seam (x : E × ℝ) (h : 0 = x.2) : d x = g x := by
    have eq (a : ℝ) : reflect a x = x := by
      rw [reflect_apply, ← h, mul_zero, h]
    apply ContinuousLinearMap.ext
    intro y
    change d x y = (3:ℝ) • d (reflect 1 x) (reflect 1 y) - (2:ℝ) • d (reflect 2 x) (reflect 2 y)
    rw [eq, eq, ← map_smul (d x), ← map_smul (d x), ← map_sub]
    apply congrArg (d x)
    rw [reflect_apply, reflect_apply]
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.smul_fst]
      module
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      ring
  have hg : ContinuousOn g (halfSpace E false) := by
    have a (r : ℝ) (hr : 0 ≤ r) := (hd.comp (reflect r).continuous.continuousOn
      (reflected r hr)).clm_comp (continuousOn_const (c := reflect (E := E) r))
    exact ((continuousOn_const (c := (3:ℝ))).smul (a 1 (by norm_num))).sub
      ((continuousOn_const (c := (2:ℝ))).smul (a 2 (by norm_num)))
  have hD : Continuous D := continuous_if_le continuous_const continuous_snd hd hg seam
  have plus (x : E × ℝ) (h : 0 ≤ x.2) :
      HasFDerivWithinAt (extend v) (D x) (halfSpace E true) x := by
    unfold D
    rw [ite_eq_left h]
    exact (hv x h).congr (fun y hy => ite_eq_left (show 0 ≤ y.2 from hy)) (ite_eq_left h)
  have minus (x : E × ℝ) (h : x.2 ≤ 0) :
      HasFDerivWithinAt (extend v) (D x) (halfSpace E false) x := by
    have eq (y : E × ℝ) (hy : y.2 ≤ 0) : extend v y =
        (3:ℝ) • v (reflect 1 y) - (2:ℝ) • v (reflect 2 y) := by
      unfold extend
      split_ifs with e
      · have he (a : ℝ) : reflect a y = y := by
          rw [reflect_apply, le_antisymm hy e, mul_zero, ← le_antisymm hy e]
        rw [he, he]
        module
      · rfl
    have e : D x = g x := by
      unfold D
      split_ifs with he
      · exact seam x (le_antisymm he h)
      · rfl
    rw [e]
    have a (r : ℝ) (hr : 0 ≤ r) := (hv _ (reflected (E := E) r hr h)).comp x
      (reflect (E := E) r).hasFDerivAt.hasFDerivWithinAt (reflected r hr)
    exact (((a 1 (by norm_num)).const_smul (3:ℝ)).sub
      ((a 2 (by norm_num)).const_smul (2:ℝ))).congr (fun y hy => eq y hy) (eq x h)
  have both (x : E × ℝ) : HasFDerivAt (extend v) (D x) x := by
    rcases lt_trichotomy 0 x.2 with h|h|h
    · exact (plus x h.le).hasFDerivAt (continuous_snd.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds h))
    · have e : halfSpace E true ∪ halfSpace E false = univ := by
        ext y
        simp [halfSpace, le_total]
      exact hasFDerivWithinAt_univ.mp (e ▸ (plus x h.le).union (minus x h.ge))
    · exact (minus x h.le).hasFDerivAt (continuous_snd.continuousAt.preimage_mem_nhds
        (Iic_mem_nhds h))
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun x => (both x).differentiableAt, (show fderiv ℝ (extend v) = D from
    funext fun x => (both x).fderiv).symm ▸ hD⟩

end Shub
