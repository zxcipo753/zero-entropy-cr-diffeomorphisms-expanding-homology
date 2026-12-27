module
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Shub.Base
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section
noncomputable section
namespace Shub
open Matrix Polynomial
open scoped ENNReal
abbrev Bit := Fin 2
abbrev Half := Fin 4 ⊕ Bit ⊕ Bit
abbrev Total := Half ⊕ Half

def block {R : Type} [CommRing R] (rev : Bool) : Matrix Bit Bit R :=
  if rev then !![1, -1; -1, 2] else !![2, 1; 1, 1]

def half {R : Type} [CommRing R] (r : Bool) : Matrix Half Half R :=
  fromBlocks 1 0 0 (fromBlocks (block r) 0 0 (block r))

def total {R : Type} [CommRing R] (r : Bool) : Matrix Total Total R :=
  fromBlocks (half r) 0 0 (half (!r))

def lowDegree : Half → ℕ
  | .inl i => ![0,1,3,4] i
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

def degree : Total → ℕ
  | .inl i => lowDegree i
  | .inr i => 14 - lowDegree i

def two (i : Bit) : Total := .inl (.inr (.inl i))

theorem only_two (x : Total) : degree x = 2 ↔ ∃ i, x = two i := by
  rcases x with (i | (i | i)) | (i | (i | i))
  all_goals fin_cases i <;> decide

theorem ranks (k : Fin 15) :
    (Finset.univ.filter (fun i : Total => degree i = k.val)).card =
    ![1,1,2,3,1,0,0,0,0,0,1,3,2,1,1] k := by
  fin_cases k <;> decide

theorem total_rank : Fintype.card Total = 16 := by
  simp [Total, Half, Bit]

theorem degree_two :
    (total false : Matrix Total Total ℤ).submatrix two two = !![2,1;1,1] := rfl

theorem graded (i j : Total) (h : degree i ≠ degree j) :
    (total false : Matrix Total Total ℤ) i j = 0 := by
  rcases i with (i | (i | i)) | (i | (i | i)) <;>
    rcases j with (j | (j | j)) | (j | (j | j)) <;>
    simp [total, half, degree, lowDegree, one_apply] at h ⊢
  all_goals rintro rfl; exact h rfl

theorem reciprocal (r : Bool) :
    (block r : Matrix Bit Bit ℤ) * block (!r) = 1 := by
  ext i k
  cases r <;> fin_cases i <;> fin_cases k <;>
    norm_num [block, mul_apply, Fin.sum_univ_two, one_apply]

theorem duality (r : Bool) :
    (half r : Matrix Half Half ℤ)ᵀ * half (!r) = 1 := by
  have e : (block r : Matrix Bit Bit ℤ)ᵀ = block r := by
    ext i k
    cases r <;> fin_cases i <;> fin_cases k <;> rfl
  simp [half, fromBlocks_transpose, e, fromBlocks_multiply, reciprocal, fromBlocks_one]

theorem total_inverse (r : Bool) :
    (total r : Matrix Total Total ℤ) * total (!r) = 1 := by
  have inv (b : Bool) : (half b : Matrix Half Half ℤ) * half (!b) = 1 := by
    simp [half, fromBlocks_multiply, reciprocal, fromBlocks_one]
  have other := inv (!r)
  simp only [Bool.not_not] at other
  simp [total, fromBlocks_multiply, inv, other, fromBlocks_one]

theorem block_poly {R : Type} [CommRing R] [Nontrivial R] (r : Bool) :
    (block r : Matrix Bit Bit R).charpoly = X^2 - 3*X + 1 := by
  rw [charpoly_fin_two, trace_fin_two, det_fin_two]
  cases r <;> norm_num [block, map_add] <;> rw [show (3:R) = 1 + 1 + 1 by ring, map_add, map_add, map_one] <;> ring

theorem total_poly {R : Type} [CommRing R] [Nontrivial R] :
    (total false : Matrix Total Total R).charpoly = (X-1)^8 * (X^2-3*X+1)^4 := by
  simp only [total, half, charpoly_fromBlocks_zero₁₂, charpoly_one, Fintype.card_fin, block_poly]
  ring

def complexAction := (total false : Matrix Total Total ℤ).map (Int.castRingHom ℂ)

theorem scalar_extension : complexAction = total false := by
  have e (r : Bool) : (block r : Matrix Bit Bit ℤ).map (Int.castRingHom ℂ) = block r := by
    ext i j
    cases r <;> fin_cases i <;> fin_cases j <;> norm_num [block]
  simp [complexAction, total, half, fromBlocks_map, Matrix.map_zero, Matrix.map_one]
  exact ⟨e false, e true⟩

theorem total_spectrum (z : ℂ) :
    z ∈ spectrum ℂ complexAction ↔ z = 1 ∨ z = lam ∨ z = 3 - (lam : ℂ) := by
  have h : (lam : ℂ)^2 = 3 * lam - 1 := by exact_mod_cast lam_eq
  have p : z^2 - 3*z + 1 = (z-lam)*(z-(3-lam)) := by
    linear_combination h
  rw [scalar_extension, mem_spectrum_iff_isRoot_charpoly, IsRoot.def, total_poly]
  simp [p, sub_eq_zero]

theorem total_radius : spectralRadius ℂ complexAction = ENNReal.ofReal lam := by
  rw [spectralRadius_eq_of_unital]
  have hl := lam_pos
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    change ‖z‖ₑ ≤ _
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases (total_spectrum z).mp hz with rfl | rfl | rfl
    · rw [norm_one]; linarith [lam_two]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    · rw [show (3:ℂ)-lam = ((3-lam:ℝ):ℂ) by norm_cast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr lam_three)]
      linarith [lam_two]
  · refine le_iSup₂_of_le (lam : ℂ) ((total_spectrum _).mpr (.inr (.inl rfl))) ?_
    change _ ≤ ‖(lam : ℂ)‖ₑ
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]

theorem iterate_radius (n : ℕ) :
    spectralRadius ℂ (complexAction ^ n) = ENNReal.ofReal (lam ^ n) := by
  have hl := lam_pos
  have h : (lam : ℂ) ∈ spectrum ℂ complexAction := (total_spectrum _).mpr (.inr (.inl rfl))
  rw [spectralRadius_eq_of_unital, spectrum.map_pow_of_nonempty ⟨_, h⟩ n]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := hz
    have a : ‖x‖ₑ ≤ ENNReal.ofReal lam := by
      rw [← total_radius, spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le x hx le_rfl
    change ‖x^n‖ₑ ≤ _
    rw [enorm_pow, ENNReal.ofReal_pow hl.le]
    exact pow_le_pow_left' a _
  · refine le_iSup₂_of_le ((lam : ℂ)^n) ⟨_,h,rfl⟩ ?_
    change _ ≤ ‖(lam : ℂ)^n‖ₑ
    rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]

end Shub
