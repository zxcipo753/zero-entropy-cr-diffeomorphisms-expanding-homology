module
public import Shub.Homology

@[expose] public section
noncomputable section
namespace Shub
open Matrix Polynomial
open scoped ENNReal
abbrev scHalf := Fin 3 ⊕ Bit ⊕ Bit
abbrev scTotal := scHalf ⊕ scHalf

def scHalfMap {R : Type} [CommRing R] (r : Bool) : Matrix scHalf scHalf R :=
  fromBlocks 1 0 0 (fromBlocks (block r) 0 0 (block r))

def scTotalMap {R : Type} [CommRing R] (r : Bool) : Matrix scTotal scTotal R :=
  fromBlocks (scHalfMap r) 0 0 (scHalfMap (!r))

def scLowDegree : scHalf → ℕ
  | .inl i => ![0,3,4] i
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

def scDegree : scTotal → ℕ
  | .inl i => scLowDegree i
  | .inr i => 14 - scLowDegree i

def scTwo (i : Bit) : scTotal := .inl (.inr (.inl i))

theorem scOnly_two (x : scTotal) : scDegree x = 2 ↔ ∃ i, x = scTwo i := by
  rcases x with (i | (i | i)) | (i | (i | i))
  all_goals fin_cases i <;> decide

theorem scRanks (k : Fin 15) :
    (Finset.univ.filter (fun i : scTotal => scDegree i = k.val)).card =
    ![1,0,2,3,1,0,0,0,0,0,1,3,2,0,1] k := by
  fin_cases k <;> decide

theorem scTotal_rank : Fintype.card scTotal = 14 := by
  simp [scTotal, scHalf, Bit]

theorem scDegree_two :
    (scTotalMap false : Matrix scTotal scTotal ℤ).submatrix scTwo scTwo = !![2,1;1,1] := rfl

theorem scGraded (i j : scTotal) (h : scDegree i ≠ scDegree j) :
    (scTotalMap false : Matrix scTotal scTotal ℤ) i j = 0 := by
  rcases i with (i | (i | i)) | (i | (i | i)) <;>
    rcases j with (j | (j | j)) | (j | (j | j)) <;>
    simp [scTotalMap, scHalfMap, scDegree, scLowDegree, one_apply] at h ⊢
  all_goals rintro rfl; exact h rfl

theorem scDuality (r : Bool) :
    (scHalfMap r : Matrix scHalf scHalf ℤ)ᵀ * scHalfMap (!r) = 1 := by
  have e : (block r : Matrix Bit Bit ℤ)ᵀ = block r := by
    ext i k
    cases r <;> fin_cases i <;> fin_cases k <;> rfl
  simp [scHalfMap, fromBlocks_transpose, e, fromBlocks_multiply, reciprocal, fromBlocks_one]

theorem scTotal_inverse (r : Bool) :
    (scTotalMap r : Matrix scTotal scTotal ℤ) * scTotalMap (!r) = 1 := by
  have inv (b : Bool) : (scHalfMap b : Matrix scHalf scHalf ℤ) * scHalfMap (!b) = 1 := by
    simp [scHalfMap, fromBlocks_multiply, reciprocal, fromBlocks_one]
  have other := inv (!r)
  simp only [Bool.not_not] at other
  simp [scTotalMap, fromBlocks_multiply, inv, other, fromBlocks_one]

theorem scTotal_poly {R : Type} [CommRing R] [Nontrivial R] :
    (scTotalMap false : Matrix scTotal scTotal R).charpoly = (X-1)^6 * (X^2-3*X+1)^4 := by
  simp only [scTotalMap, scHalfMap, charpoly_fromBlocks_zero₁₂, charpoly_one, Fintype.card_fin, block_poly]
  ring

def scComplexAction := (scTotalMap false : Matrix scTotal scTotal ℤ).map (Int.castRingHom ℂ)

theorem scScalar_extension : scComplexAction = scTotalMap false := by
  have e (r : Bool) : (block r : Matrix Bit Bit ℤ).map (Int.castRingHom ℂ) = block r := by
    ext i j
    cases r <;> fin_cases i <;> fin_cases j <;> norm_num [block]
  simp [scComplexAction, scTotalMap, scHalfMap, fromBlocks_map, Matrix.map_zero, Matrix.map_one]
  exact ⟨e false, e true⟩

theorem scTotal_spectrum (z : ℂ) :
    z ∈ spectrum ℂ scComplexAction ↔ z = 1 ∨ z = lam ∨ z = 3 - (lam : ℂ) := by
  have h : (lam : ℂ)^2 = 3 * lam - 1 := by exact_mod_cast lam_eq
  have p : z^2 - 3*z + 1 = (z-lam)*(z-(3-lam)) := by
    linear_combination h
  rw [scScalar_extension, mem_spectrum_iff_isRoot_charpoly, IsRoot.def, scTotal_poly]
  simp [p, sub_eq_zero]

theorem scTotal_radius : spectralRadius ℂ scComplexAction = ENNReal.ofReal lam := by
  rw [spectralRadius_eq_of_unital]
  have hl := lam_pos
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    change ‖z‖ₑ ≤ _
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases (scTotal_spectrum z).mp hz with rfl | rfl | rfl
    · rw [norm_one]; linarith [lam_two]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    · rw [show (3:ℂ)-lam = ((3-lam:ℝ):ℂ) by norm_cast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr lam_three)]
      linarith [lam_two]
  · refine le_iSup₂_of_le (lam : ℂ) ((scTotal_spectrum _).mpr (.inr (.inl rfl))) ?_
    change _ ≤ ‖(lam : ℂ)‖ₑ
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]

def retain : scHalf → Half
  | .inl i => .inl (![0,2,3] i)
  | .inr j => .inr j

def inclusion : scTotal → Total := Sum.map retain retain

theorem deletion (i : scTotal) :
    degree (inclusion i) = scDegree i ∧ scDegree i ≠ 1 ∧ scDegree i ≠ 13 := by
  rcases i with (i | (i | i)) | (i | (i | i))
  all_goals fin_cases i <;> decide

theorem retained_action (r : Bool) :
    (total r : Matrix Total Total ℤ).submatrix inclusion inclusion = scTotalMap r := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j)
  all_goals try rfl
  all_goals fin_cases i <;> fin_cases j <;> rfl

def lefschetz {I : Type} [Fintype I] [DecidableEq I] (d : I → ℕ)
    (A : Matrix I I ℤ) (n : ℕ) := ∑ i, (-1 : ℤ)^(d i) * (A^n) i i

theorem diag_power {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : Matrix I I ℤ) (B : Matrix J J ℤ) (n : ℕ) :
    (fromBlocks A 0 0 B)^n = fromBlocks (A^n) 0 0 (B^n) := by
  induction n with
  | zero => simp [fromBlocks_one]
  | succ n ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]

theorem surgery_lefschetz (r : Bool) (n : ℕ) :
    lefschetz scDegree (scTotalMap r) n = 2 := by
  simp [lefschetz, scTotalMap, scHalfMap, diag_power, Fintype.sum_sum_type,
    scDegree, scLowDegree, Fin.sum_univ_three]

theorem double_lefschetz (r : Bool) (n : ℕ) :
    lefschetz degree (total r) n = 0 := by
  simp [lefschetz, total, half, diag_power, Fintype.sum_sum_type,
    degree, lowDegree, Fin.sum_univ_four]

/-- The exact segment at the two middle groups, with injective last arrow. -/
theorem exterior_iso {E M Y Z : Type*} [AddCommGroup E] [AddCommGroup M]
    [AddCommGroup Y] [AddCommGroup Z] (i : E →+ M) (d : M →+ Y) (j : Y →+ Z)
    (hi : Function.Injective i) (exactM : ∀ x, d x = 0 ↔ ∃ e, i e = x)
    (exactY : ∀ y, j y = 0 ↔ ∃ x, d x = y) (hj : Function.Injective j) :
    ∃ e : E ≃+ M, ∀ x, e x = i x := by
  have sur : Function.Surjective i := by
    intro x
    apply (exactM x).mp
    apply hj
    rw [map_zero]
    exact (exactY _).mpr ⟨x,rfl⟩
  exact ⟨AddEquiv.ofBijective i ⟨hi,sur⟩, fun _ => rfl⟩

theorem kill_generator {G : Type*} [Group G] (q : Multiplicative ℤ →* G)
    (sur : Function.Surjective q) (circle : q (Multiplicative.ofAdd 1) = 1) :
    Subsingleton G := by
  have all (x : G) : x = 1 := by
    obtain ⟨z,rfl⟩ := sur x
    have hz : z = (Multiplicative.ofAdd (1:ℤ)) ^ z.toAdd := by
      apply Multiplicative.toAdd.injective
      simp
    conv => lhs; rw [hz]
    rw [map_zpow,circle,one_zpow]
  exact ⟨fun x y => (all x).trans (all y).symm⟩

end Shub
