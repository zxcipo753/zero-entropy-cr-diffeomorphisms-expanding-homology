module
public import Shub.Base
public import Mathlib.Dynamics.TopologicalEntropy.Subset

@[expose] public section
noncomputable section
namespace Shub
open Dynamics Filter Set ExpGrowth
open scoped ENNReal Uniformity

abbrev Tape := ℤ → Bool
abbrev Passage := {x : Tape // Monotone x}

def shift (k : ℤ) (x : Passage) : Passage :=
  ⟨fun j => x.val (j + k), fun _ _ h => x.property (add_le_add_left h _)⟩

theorem compact_passage : CompactSpace Passage := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {x : Tape | Monotone x}
  rw [show {x : Tape | Monotone x} = ⋂ i, ⋂ j, ⋂ _ : i ≤ j, {x : Tape | x i ≤ x j} by
    ext; simp [Monotone]]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_discrete (s := {p : Bool × Bool | p.1 ≤ p.2})).preimage
      ((show Continuous (fun x : Tape => x i) from continuous_apply i).prodMk
        (show Continuous (fun x : Tape => x j) from continuous_apply j))

theorem shift_homeomorphism (k : ℤ) :
    ∃ e : Passage ≃ₜ Passage, ⇑e = shift k ∧ ⇑e.symm = shift (-k) := by
  have c (a : ℤ) : Continuous (shift a) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (i+a)).comp continuous_subtype_val
  exact ⟨⟨⟨shift k, shift (-k), fun x => Subtype.ext (funext fun i => by simp [shift]),
    fun x => Subtype.ext (funext fun i => by simp [shift])⟩, c k, c (-k)⟩, rfl, rfl⟩

theorem shift_iterate (k : ℤ) (n : ℕ) (x : Passage) (i : ℤ) :
    ((shift k)^[n] x).val i = x.val (i+n*k) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((shift k)^[n] x).val (i+k) = _
    rw [ih]
    apply congrArg x.val
    push_cast
    ring

theorem cover_of_code {Y C : Type*} [Fintype C] (f : Y → Y) (U : SetRel Y Y)
    (n : ℕ) (code : Y → C)
    (small : ∀ x y, code x = code y → (x,y) ∈ dynEntourage f U n) :
    coverMincard f univ U n ≤ Fintype.card C := by
  classical
  let _ := Fintype.ofFinite (Set.range code)
  let s := Finset.univ.image (fun a : Set.range code => a.property.choose)
  have h : IsDynCoverOf f univ U n s := by
    intro x _
    let a : Set.range code := ⟨code x, x, rfl⟩
    exact ⟨a.property.choose, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
      small _ _ a.property.choose_spec.symm⟩
  refine h.coverMincard_le_card.trans ?_
  exact_mod_cast (Finset.card_image_le.trans (show Finset.univ.card ≤ Fintype.card C from
    (Finset.card_univ.trans_le (Fintype.card_subtype_le _))))

def active (S : Finset ℤ) (x : Passage) := S.filter fun i => x.val i = true

theorem same_name (S : Finset ℤ) (x y : Passage)
    (e : (active S x).card = (active S y).card) :
    ∀ i ∈ S, x.val i = y.val i := by
  have sub : active S x ⊆ active S y ∨ active S y ⊆ active S x := by
    by_contra! h
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h.1
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h.2
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,d⟩ := Finset.mem_filter.mp hj
    rcases le_total i j with l|l
    · exact hj' (Finset.mem_filter.mpr ⟨c, Bool.le_iff_imp.mp (x.property l) b⟩)
    · exact hi' (Finset.mem_filter.mpr ⟨a, Bool.le_iff_imp.mp (y.property l) d⟩)
  have eq : active S x = active S y := sub.elim
    (fun h => Finset.eq_of_subset_of_card_le h e.ge)
    (fun h => (Finset.eq_of_subset_of_card_le h e.le).symm)
  intro i hi
  have h : i ∈ active S x ↔ i ∈ active S y := by rw [eq]
  simpa [active, hi] using h

theorem linear_entropy {Y : Type*} [UniformSpace Y] [Nonempty Y] (f : Y → Y)
    (h : ∀ U ∈ 𝓤 Y, ∃ a : ℕ, ∀ n : ℕ, coverMincard f univ U n ≤ ↑(n*a+1)) :
    coverEntropy f univ = 0 := by
  refine le_antisymm (iSup₂_le fun U hu => ?_) (coverEntropy_nonneg f univ_nonempty)
  obtain ⟨a,ha⟩ := h U hu
  by_contra! hpos
  obtain ⟨r,hr,hr'⟩ := EReal.lt_iff_exists_real_btwn.mp hpos
  have rp : 0 < r := by exact_mod_cast hr
  have hp := Real.one_lt_exp_iff.mpr rp
  let b := (a : ℝ)/(Real.exp r - 1) + 1
  have hb : 1 ≤ b := by unfold b; exact le_add_of_nonneg_left (by positivity)
  apply not_le.mpr hr'
  rw [← Real.log_exp r, ← ENNReal.log_ofReal_of_pos (Real.exp_pos r), ← expGrowthSup_pow]
  apply expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal b) ENNReal.ofReal_ne_top
  refine Eventually.of_forall fun n => (ENat.toENNReal_mono (ha n)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have u := one_add_mul_le_pow (show -2 ≤ Real.exp r - 1 by linarith) n
  rw [add_sub_cancel] at u
  have v : (a:ℝ) ≤ b*(Real.exp r-1) := by
    unfold b
    rw [add_mul, div_mul_cancel₀ _ (by linarith)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ b by linarith),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem window (U : SetRel Passage Passage) (h : U ∈ 𝓤 Passage) :
    ∃ S : Finset ℤ, ∀ x y : Passage, (∀ i ∈ S, x.val i = y.val i) → (x,y) ∈ U := by
  rw [uniformity_subtype, Pi.uniformity] at h
  obtain ⟨V,hV,sub⟩ := mem_comap.mp h
  obtain ⟨I,hI,W,hW,rfl⟩ := mem_iInf.mp hV
  refine ⟨hI.toFinset, fun x y e => sub (mem_iInter.mpr fun i => ?_)⟩
  obtain ⟨s,hs,hs'⟩ := mem_comap.mp (hW i)
  apply hs'
  change (x.val i, y.val i) ∈ s
  rw [e _ (hI.mem_toFinset.mpr i.property)]
  exact refl_mem_uniformity hs

theorem symbolic_zero (k : ℤ) : coverEntropy (shift k) univ = 0 := by
  let : Nonempty Passage := ⟨⟨fun _ => false, monotone_const⟩⟩
  apply linear_entropy
  intro U hu
  obtain ⟨S,hs⟩ := window U hu
  refine ⟨S.card, fun n => ?_⟩
  let T := (Finset.range n).biUnion fun j => S.image (fun i => i+(j:ℤ)*k)
  have ht : T.card ≤ n*S.card := by
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (fun i _ => Finset.card_image_le)).trans (by simp)
  let code (x : Passage) : Fin (n*S.card+1) :=
    ⟨(active T x).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans ht)⟩
  rw [← Fintype.card_fin (n*S.card+1)]
  apply cover_of_code _ _ _ code
  intro x y he
  apply mem_dynEntourage.mpr
  intro j hj
  apply hs
  intro i hi
  rw [shift_iterate, shift_iterate]
  exact same_name T x y (congrArg Fin.val he) _ (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)

theorem moving_word : ∃ x, shift 1 x ≠ x := by
  let x : Passage := ⟨fun i => decide (0 < i), by
    intro i j h
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun a => a.trans_le h⟩
  refine ⟨x, fun e => ?_⟩
  have h := congrArg (fun y : Passage => y.val 0) e
  norm_num [shift, x] at h

end Shub
