module
public import Shub.Recurrence

@[expose] public section
noncomputable section
namespace Shub
open Set Function Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {f : X → X}

/-- Recurrence rules out drift in either direction, even for expanding gains. -/
theorem radial_return (x : X)
    (hr : ∀ s ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, f^[n] x ∈ s)
    (r : X → ℝ) (hc : Continuous r) (g : ℝ → ℝ) (hg : Monotone g)
    (step : ∀ n : ℕ, r (f^[n+1] x) = g (r (f^[n] x))) :
    r (f x) = r x := by
  have init : r (f x) = g (r x) := step 0
  rcases lt_trichotomy (r (f x)) (r x) with a|a|a
  · have down (n : ℕ) : r (f^[n] x) ≤ r x := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [step]; exact (hg ih).trans (init ▸ a.le)
    obtain ⟨n,hn,h⟩ := ((hr {y | r (f x) < r y}
      (hc.continuousAt.preimage_mem_nhds (lt_mem_nhds a))).and_eventually
        (eventually_ge_atTop 1)).exists
    cases n with
    | zero => omega
    | succ n =>
      change r (f x) < r (f^[n+1] x) at hn
      rw [step, init] at hn
      exact False.elim ((hg (down n)).not_gt hn)
  · exact a
  · have up (n : ℕ) : r x ≤ r (f^[n] x) := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [step]; exact (show r x ≤ g (r x) by rw [← init]; exact a.le).trans (hg ih)
    obtain ⟨n,hn,h⟩ := ((hr {y | r y < r (f x)}
      (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds a))).and_eventually
        (eventually_ge_atTop 1)).exists
    cases n with
    | zero => omega
    | succ n =>
      change r (f^[n+1] x) < r (f x) at hn
      rw [step, init] at hn
      exact False.elim ((hg (up n)).not_gt hn)

/-- Coordinates on one closed half. The radius observables extend continuously
to the double. Only their restrictions to this half enter the update rules. -/
def trapping (f : X → X) (C : Set X) : Prop :=
  MapsTo f C C ∧ ∃ (Y V : Type) (D : X → ℝ) (t : X → ℝ) (p : X → Y) (r : X → ℝ)
    (v : Bool → X → V) (a : Bool → X → ℝ) (g : Bool → ℝ → ℝ → ℝ),
    Continuous D ∧ Continuous r ∧ (∀ i, Continuous (a i)) ∧
    (∀ i u, Monotone (g i u)) ∧
    InjOn (fun x => (t x, p x, fun i => v i x)) C ∧
    (∀ x ∈ C, 0 ≤ D x) ∧
    (∀ x ∈ C, ∀ n, ∑ j ∈ Finset.range n, D (f^[j] x) ≤ 450) ∧
    ∀ x ∈ C, D x = 0 →
      t (f x) = t x ∧ r (f x) = r x / 4 ∧
      (r x = 0 → p (f x) = p x) ∧
      ∀ i, a i (f x) = g i (t x) (a i x) ∧
        (a i (f x) = a i x → v i (f x) = v i x)

variable [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem pin_half (hf : MeasurePreserving f μ μ) {C : Set X} (h : trapping f C) :
    ∀ᵐ x ∂μ, x ∈ C → f x = x := by
  obtain ⟨inv,Y,V,D,t,p,r,v,a,g,hD,hR,hA,hg,inj,hp,hb,stall⟩ := h
  have recur := hf.conservative.ae_frequently_mem_of_mem_nhds
  have hz : ∀ᵐ x ∂μ, x ∈ C → D x = 0 := by
    filter_upwards [recur] with x hr
    intro hx
    apply le_antisymm _ (hp x hx)
    by_contra! hh
    have b := (summable_of_sum_range_le (f := fun j => D (f^[j] x))
      (fun j => hp _ (inv.iterate j hx)) (hb x hx)).tendsto_atTop_zero.eventually
        (gt_mem_nhds (half_pos hh))
    have u := hr {y | D x / 2 < D y}
      (hD.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hh)))
    obtain ⟨n,hn,hn'⟩ := (u.and_eventually b).exists
    exact lt_asymm hn hn'
  have all := ae_all_iff.mpr fun n : ℕ => (hf.iterate n).quasiMeasurePreserving.ae hz
  filter_upwards [all,recur] with x hx hr
  intro hC
  have s (n : ℕ) := stall _ (inv.iterate n hC) (hx n (inv.iterate n hC))
  have time (n : ℕ) : t (f^[n] x) = t x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', (s n).1, ih]
  have rad := radial_return (f := f) x hr r hR (fun z => z/4)
    (fun _ _ e => div_le_div_of_nonneg_right e (by norm_num))
    (fun n => by rw [iterate_succ_apply']; exact (s n).2.1)
  have h0 := stall x hC (hx 0 hC)
  have pole : r x = 0 := by linarith [h0.2.1]
  apply inj (inv hC) hC
  refine Prod.ext h0.1 (Prod.ext (h0.2.2.1 pole) (funext fun i => (h0.2.2.2 i).2 ?_))
  apply radial_return (f := f) x hr _ (hA i) _ (hg i (t x))
  intro n
  rw [iterate_succ_apply', ((s n).2.2.2 i).1, time]

theorem pin_double (F : X ≃ X) (hf : MeasurePreserving F μ μ)
    (hb : MeasurePreserving F.symm μ μ) (P N : Set X) (cover : P ∪ N = univ)
    (plus : trapping F P) (minus : trapping F.symm N) :
    ∀ᵐ x ∂μ, F x = x := by
  filter_upwards [pin_half hf plus, pin_half hb minus] with x a b
  have hx : x ∈ P ∪ N := by rw [cover]; trivial
  exact hx.elim a (fun hn => (F.symm_apply_eq.mp (b hn)).symm)

end Shub
