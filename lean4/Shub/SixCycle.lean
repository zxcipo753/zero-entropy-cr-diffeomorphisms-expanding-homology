module
public import Shub.HyperbolicFix

@[expose] public section
noncomputable section
namespace Shub
open Set Function Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {F : X ≃ₜ X}

def connection (F : X ≃ₜ X) (u w : X) :=
  ∃ z, Tendsto (fun n => F.symm^[n] z) atTop (𝓝 u) ∧
       Tendsto (fun n => F^[n] z) atTop (𝓝 w)

theorem clock_limit (g : ℝ → ℝ) (a b t : ℝ) (ht : t ∈ Ioo a b)
    (cg : Continuous g) (step : ∀ z ∈ Ioo a b, z < g z ∧ g z < b) :
    Tendsto (fun n => g^[n] t) atTop (𝓝 b) := by
  have mem (n : ℕ) : g^[n] t ∈ Ioo a b := by
    induction n with
    | zero => exact ht
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨ih.1.trans (step _ ih).1,(step _ ih).2⟩
  have mono : Monotone (fun n => g^[n] t) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [iterate_succ_apply']
    exact (step _ (mem n)).1.le
  let p := ⨆ n : ℕ, g^[n] t
  have lim : Tendsto (fun n => g^[n] t) atTop (𝓝 p) :=
    tendsto_atTop_ciSup mono ⟨b, by rintro _ ⟨n,rfl⟩; exact (mem n).2.le⟩
  have eq : g p = p := by
    apply tendsto_nhds_unique (cg.continuousAt.tendsto.comp lim)
    simpa only [comp_def,iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr lim
  have ub : p ≤ b := le_of_tendsto lim (.of_forall fun i => (mem i).2.le)
  have pb : p = b := by
    by_contra h
    exact (step p ⟨ht.1.trans_le (mono.ge_of_tendsto lim 0),ub.lt_of_ne h⟩).1.ne eq.symm
  rwa [pb] at lim

def poleArc (F : X ≃ₜ X) (u w : X) :=
  ∃ (z : ℝ → X) (g : ℝ ≃ₜ ℝ), Continuous z ∧ z 55 = u ∧ z 125 = w ∧
    StrictMono g ∧ g 55 = 55 ∧ g 125 = 125 ∧
    ∀ t ∈ Ioo (55:ℝ) 125, t < g t ∧ F (z t) = z (g t)

theorem pole_link {u w : X} (arc : poleArc F u w) : connection F u w := by
  obtain ⟨z,g,cz,rfl,rfl,m,a,b,step⟩ := arc
  have start : (90:ℝ) ∈ Ioo 55 125 := by constructor <;> norm_num
  have forward (t) (h : t ∈ Ioo (55:ℝ) 125) : g t ∈ Ioo (55:ℝ) 125 :=
    ⟨a ▸ m h.1,b ▸ m h.2⟩
  have back (t) (h : t ∈ Ioo (55:ℝ) 125) : g.symm t ∈ Ioo (55:ℝ) 125 := by
    constructor
    · apply m.lt_iff_lt.mp; rw [a,g.apply_symm_apply]; exact h.1
    · apply m.lt_iff_lt.mp; rw [b,g.apply_symm_apply]; exact h.2
  have fwd (n : ℕ) : g^[n] 90 ∈ Ioo (55:ℝ) 125 ∧ F^[n] (z 90) = z (g^[n] 90) := by
    induction n with
    | zero => exact ⟨start,rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih.2]
      exact ⟨forward _ ih.1,(step _ ih.1).2⟩
  let r := fun t => -g.symm (-t)
  have rev (n : ℕ) : -(r^[n] (-90)) ∈ Ioo (55:ℝ) 125 ∧
      F.symm^[n] (z 90) = z (-(r^[n] (-90))) := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih.2]
      simp only [r,neg_neg]
      have h := back _ ih.1
      refine ⟨h,F.symm_apply_eq.mpr ?_⟩
      rw [(step _ h).2,g.apply_symm_apply]
  have lim := clock_limit g 55 125 90 start g.continuous
    (fun t ht => ⟨(step t ht).1,(forward t ht).2⟩)
  have lim' := clock_limit r (-125) (-55) (-90) (by constructor <;> norm_num)
    (by unfold r; fun_prop) (by
      intro t ht
      rcases ht with ⟨lo,hi⟩
      have h := back (-t) ⟨by linarith,by linarith⟩
      have e := (step _ h).1
      rw [g.apply_symm_apply] at e
      unfold r
      constructor <;> linarith [h.1])
  refine ⟨z 90,?_,?_⟩
  · simp_rw [fun n => (rev n).2]
    simpa only [comp_def,neg_neg] using (cz.tendsto _).comp lim'.neg
  · simp_rw [fun n => (fwd n).2]
    exact (cz.tendsto _).comp lim

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def tailPoint (z : ℝ × V → X) (r a b : ℝ) (v : V) (n : ℕ) :=
  z (a^n*r,b^n • v)

theorem tail_limit (z : ℝ × V → X) (cz : ContinuousAt z (0,0)) (r a b : ℝ) (v : V)
    (ha : 0 ≤ a) (ua : a < 1) (hb : 0 ≤ b) (ub : b < 1) :
    Tendsto (tailPoint z r a b v) atTop (𝓝 (z (0,0))) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha ua).mul_const r).prodMk_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb ub).smul_const v)
  rw [zero_mul,zero_smul] at h
  exact cz.tendsto.comp h

end Shub
