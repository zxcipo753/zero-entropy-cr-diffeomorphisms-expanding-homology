module
public import Shub.Returns
public import Shub.Dim8

@[expose] public section
noncomputable section
namespace Shub
open Filter Dynamics ExpGrowth Set Function
open scoped ENNReal Uniformity Topology

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
theorem iterateCover8 (f : X → X) {k : ℕ} (hk : 0 < k) (U : SetRel X X) (n : ℕ) :
    coverMincard f univ U n ≤ coverMincard (f^[k]) univ (dynEntourage f U k) n := by
  apply biInf_mono
  intro s h
  apply h.mono_entourage
  rintro ⟨x,y⟩ hxy
  apply mem_dynEntourage.mpr
  intro j hj
  have a := mem_dynEntourage.mp (mem_dynEntourage.mp hxy (j/k)
    ((Nat.div_le_self j k).trans_lt hj)) (j%k) (Nat.mod_lt j hk)
  rwa [← iterate_mul,← iterate_add_apply,← iterate_add_apply,Nat.mod_add_div] at a

theorem finitePeriod8 (F : X ≃ₜ X) (fin : (omegaSet F).Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ omegaSet F, F^[k] x = x := by
  classical
  have inv : MapsTo F (omegaSet F) (omegaSet F) := by
    intro x hx U hU
    obtain ⟨y,hy,n,hn,ret⟩ := hx _ (F.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨F y,hy,n,hn,by rw [← iterate_succ_apply,iterate_succ_apply']; exact ret⟩
  let := fin.fintype
  let f : omegaSet F → omegaSet F := fun x => ⟨F x,inv x.property⟩
  have inj : Injective f := fun _ _ e => Subtype.ext (F.injective (congrArg Subtype.val e))
  let p : Equiv.Perm (omegaSet F) :=
    Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have act (x : omegaSet F) (n : ℕ) : F^[n] x.val = (p^[n] x).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply' p,ih]; rfl
  refine ⟨orderOf p,orderOf_pos p,fun x hx => ?_⟩
  have a := act ⟨x,hx⟩ (orderOf p)
  rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one] at a
  exact a

variable [CompactSpace X] [Nonempty X]

/-- Finiteness alone suffices. A permutation of the nonwandering points is allowed. -/
theorem finiteOmegaEntropy (F : X ≃ₜ X) (fin : (omegaSet F).Finite) :
    coverEntropy F univ = 0 := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨k,hk,fix⟩ := finitePeriod8 F fin
  have sub : omegaSet (F^[k]) ⊆ omegaSet F := by
    intro x hx U hU
    obtain ⟨y,hy,n,hn,ret⟩ := hx U hU
    exact ⟨y,hy,k*n,Nat.mul_pos hk hn,by rw [iterate_mul]; exact ret⟩
  have zero := global_zero (F.continuous.iterate k)
    (supported_returns (fun x hx => fix x (sub hx)))
  refine le_antisymm (iSup₂_le fun U hu => ?_) (coverEntropy_nonneg F univ_nonempty)
  rw [← zero]
  apply le_trans _ (coverEntropyEntourage_le_coverEntropy (F^[k]) univ
    (dynEntourage_mem_uniformity (CompactSpace.uniformContinuous_of_continuous F.continuous) hu k))
  exact expGrowthSup_monotone fun n => ENat.toENNReal_mono (iterateCover8 F hk U n)

theorem entropyComparison8 (F : X ≃ₜ X) (fin : (omegaSet F).Finite) (n : ℕ) (hn : 0 < n) :
    coverEntropy F univ < (Real.log (spectralRadius ℂ ((complex8 false)^n)).toReal : EReal) := by
  rw [finiteOmegaEntropy F fin,powers8,ENNReal.toReal_ofReal (pow_pos lam_pos n).le]
  exact_mod_cast Real.log_pos (one_lt_pow₀ (show 1 < lam by linarith [lam_two]) hn.ne')

end Shub
