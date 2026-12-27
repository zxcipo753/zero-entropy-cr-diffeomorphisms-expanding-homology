module
public import Shub.Surgery14

@[expose] public section
noncomputable section
namespace Shub
open Matrix Polynomial
open scoped ENNReal

/-- The two opposite twists of the punctured torus. -/
theorem twists8 : (!![1,1;0,1] : Matrix Bit Bit ℤ) * !![1,0;1,1] = block false := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two, block]

abbrev Low8 := Unit ⊕ Bit ⊕ Bit
abbrev Basis8 := Low8 ⊕ Low8

def low8 : Low8 → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

def grade8 : Basis8 → ℕ
  | .inl i => low8 i
  | .inr i => 8 - low8 i

def lowMap8 {R : Type} [CommRing R] (r : Bool) : Matrix Low8 Low8 R :=
  fromBlocks 1 0 0 (fromBlocks (block r) 0 0 (block r))

def action8 {R : Type} [CommRing R] (r : Bool) : Matrix Basis8 Basis8 R :=
  fromBlocks (lowMap8 r) 0 0 (lowMap8 (!r))

def inclusion8 (high three : Bool) (i : Bit) : Basis8 :=
  let j : Low8 := .inr (if three then .inr i else .inl i)
  if high then .inr j else .inl j

theorem blocks8 (r high three : Bool) :
    (action8 r : Matrix Basis8 Basis8 ℤ).submatrix (inclusion8 high three)
      (inclusion8 high three) = block (if high then !r else r) := by
  cases high <;> cases three <;> rfl

theorem onTwo8 :
    (action8 false : Matrix Basis8 Basis8 ℤ).submatrix (inclusion8 false false)
      (inclusion8 false false) = !![2,1;1,1] := rfl

theorem onlyTwo8 (i : Basis8) : grade8 i = 2 ↔ ∃ j, i = inclusion8 false false j := by
  rcases i with (i | (i | i)) | (i | (i | i))
  all_goals fin_cases i <;> decide

theorem graded8 (r : Bool) (i j : Basis8) (h : grade8 i ≠ grade8 j) :
    (action8 r : Matrix Basis8 Basis8 ℤ) i j = 0 := by
  rcases i with (i | (i | i)) | (i | (i | i)) <;>
    rcases j with (j | (j | j)) | (j | (j | j)) <;>
    simp [action8,lowMap8,grade8,low8] at h ⊢

theorem dual8 (r : Bool) :
    (lowMap8 r : Matrix Low8 Low8 ℤ)ᵀ * lowMap8 (!r) = 1 := by
  have e : (block r : Matrix Bit Bit ℤ)ᵀ = block r := by
    ext i j
    cases r <;> fin_cases i <;> fin_cases j <;> rfl
  simp [lowMap8, fromBlocks_transpose, e, fromBlocks_multiply, reciprocal, fromBlocks_one]

theorem inverse8 (r : Bool) :
    (action8 r : Matrix Basis8 Basis8 ℤ) * action8 (!r) = 1 := by
  have inv (b : Bool) : (lowMap8 b : Matrix Low8 Low8 ℤ) * lowMap8 (!b) = 1 := by
    simp [lowMap8, fromBlocks_multiply, reciprocal, fromBlocks_one]
  have other := inv (!r)
  simp only [Bool.not_not] at other
  simp [action8, fromBlocks_multiply, inv, other, fromBlocks_one]

/-- Determines the forward map in the basis carried by the inverse-invariant half. -/
theorem fromInverse8 (D : Matrix Bit Bit ℤ) (h : D * block true = 1) :
    D = !![2,1;1,1] := by
  change D = block false
  have e := congrArg (fun M => M * (block false : Matrix Bit Bit ℤ)) h
  simpa only [Matrix.mul_assoc, show (block true : Matrix Bit Bit ℤ) * block false = 1
    from reciprocal true, Matrix.mul_one, Matrix.one_mul] using e

theorem polynomial8 {R : Type} [CommRing R] [Nontrivial R] (r : Bool) :
    (action8 r : Matrix Basis8 Basis8 R).charpoly = (X-1)^2 * (X^2-3*X+1)^4 := by
  simp only [action8,lowMap8,charpoly_fromBlocks_zero₁₂,charpoly_one,Fintype.card_unit,block_poly]
  ring

theorem lefschetz8 (r : Bool) (n : ℕ) : lefschetz grade8 (action8 r) n = 2 := by
  simp [lefschetz,action8,lowMap8,diag_power,Fintype.sum_sum_type,grade8,low8]

def complex8 (r : Bool) := (action8 r : Matrix Basis8 Basis8 ℤ).map (Int.castRingHom ℂ)

theorem extension8 (r : Bool) : complex8 r = action8 r := by
  have e (b : Bool) : (block b : Matrix Bit Bit ℤ).map (Int.castRingHom ℂ) = block b := by
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;> norm_num [block]
  simp [complex8,action8,lowMap8,fromBlocks_map,Matrix.map_zero,Matrix.map_one]
  exact ⟨e r,e (!r)⟩

theorem spectrum8 (r : Bool) (z : ℂ) :
    z ∈ spectrum ℂ (complex8 r) ↔ z = 1 ∨ z = lam ∨ z = 3 - (lam : ℂ) := by
  have h : (lam : ℂ)^2 = 3 * lam - 1 := by exact_mod_cast lam_eq
  have p : z^2 - 3*z + 1 = (z-lam)*(z-(3-lam)) := by linear_combination h
  rw [extension8, mem_spectrum_iff_isRoot_charpoly, IsRoot.def, polynomial8]
  simp [p, sub_eq_zero]

theorem powers8 (r : Bool) (n : ℕ) :
    spectralRadius ℂ ((complex8 r)^n) = ENNReal.ofReal (lam^n) := by
  have e : spectrum ℂ (complex8 r) = spectrum ℂ complexAction := by
    ext z
    rw [spectrum8,total_spectrum]
  have a : (1 : ℂ) ∈ spectrum ℂ (complex8 r) := (spectrum8 _ _).mpr (.inl rfl)
  have b : (1 : ℂ) ∈ spectrum ℂ complexAction := e ▸ a
  rw [← iterate_radius, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum.map_pow_of_nonempty ⟨_,a⟩ n,spectrum.map_pow_of_nonempty ⟨_,b⟩ n,e]

theorem radius8 (r : Bool) : spectralRadius ℂ (complex8 r) = ENNReal.ofReal lam := by
  simpa using powers8 r 1

theorem h2Radius8 (r : Bool) :
    spectralRadius ℂ ((block r : Matrix Bit Bit ℤ).map (Int.castRingHom ℂ)) =
      ENNReal.ofReal lam := by
  have e : (block r : Matrix Bit Bit ℤ).map (Int.castRingHom ℂ) = block r := by
    ext i j
    cases r <;> fin_cases i <;> fin_cases j <;> norm_num [block]
  have h : (lam : ℂ)^2 = 3 * lam - 1 := by exact_mod_cast lam_eq
  have sp (z : ℂ) : z ∈ spectrum ℂ (block r : Matrix Bit Bit ℂ) ↔
      z = lam ∨ z = 3 - (lam : ℂ) := by
    have p : z^2 - 3*z + 1 = (z-lam)*(z-(3-lam)) := by linear_combination h
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, block_poly]
    simp [p, sub_eq_zero]
  rw [e,spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rw [← radius8 r,spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z ((spectrum8 _ _).mpr (.inr ((sp _).mp hz))) le_rfl
  · refine le_iSup₂_of_le (lam : ℂ) ((sp _).mpr (.inl rfl)) ?_
    change _ ≤ ‖(lam : ℂ)‖ₑ
    rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lam_pos]

end Shub
