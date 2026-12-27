module
public import Shub.HyperbolicFix
public import Shub.Surgery8
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Shub
open Matrix Polynomial

/-- Time side, period, clock root, and register state.
States 0,1,2,3 mean first wait, second wait at zero, positive axis, negative axis. -/
abbrev South8 := Bool × Bool × Bool × Fin 4
abbrev Points8 := South8 ⊕ (Bool × Bool)

theorem counts8 : Fintype.card (Bool × South8) = 64 ∧ Fintype.card South8 = 32 ∧
    Fintype.card Points8 = 36 := by simp [Points8,South8]

/-- Magnitude above one, and whether to use it directly in trapping time. -/
def factor8 (p : Points8) (i : Fin 8) : Fin 8 × Bool :=
  match p with
  | .inl (_,_,late,s) =>
    if i = 0 then (if late then 1 else 0,late)
    else if i.val ≤ 4 then (if s = 0 then 2 else 3,s != 0)
    else if s = 0 then (4,false)
    else if s = 1 then (5,true)
    else if i = 5 then (6,false)
    else (7,s == 3)
  | .inr (minus,repel) =>
    if minus then (if i = 0 then (7,repel) else (2,false))
    else if i.val < 2 then (2,false) else (7,repel)

def reverse8 : Points8 → Bool
  | .inl p => p.1
  | .inr q => q.1

def expands8 (rev : Bool) (p : Points8) (i : Fin 8) :=
  (factor8 p i).2 ^^ reverse8 p ^^ rev

def scale8 (L : ℝ) : Fin 8 → ℝ :=
  ![45/37,53/45,4,2,L^8,L,16,Real.exp 1]

def mult8 (L : ℝ) (rev : Bool) (p : Points8) (i : Fin 8) :=
  let a := scale8 L (factor8 p i).1
  if expands8 rev p i then a else a⁻¹

theorem scaleBounds8 {L : ℝ} (h : 4 < L) (j : Fin 8) :
    1 < scale8 L j ∧ scale8 L j ≤ L^8 := by
  have a : 16 ≤ L^8 := by
    exact le_trans (by norm_num : (16:ℝ) ≤ 4^8) (pow_le_pow_left₀ (by norm_num) h.le _)
  have b : L ≤ L^8 := le_self_pow₀ (by linarith) (by decide)
  fin_cases j <;> norm_num [scale8] <;>
    (try constructor) <;> linarith [Real.exp_one_lt_three,Real.one_lt_exp_iff.mpr one_pos]

theorem multBounds8 {L : ℝ} (h : 4 < L) (rev : Bool) (p : Points8) (i : Fin 8) :
    0 < mult8 L rev p i ∧ mult8 L rev p i ≤ L^8 ∧ mult8 L rev p i ≠ 1 ∧
    (1 < mult8 L rev p i ↔ expands8 rev p i = true) := by
  obtain ⟨a,b⟩ := scaleBounds8 h (factor8 p i).1
  have c := inv_lt_one_of_one_lt₀ a
  unfold mult8
  dsimp only
  split
  next e => exact ⟨by linarith,b,a.ne',iff_of_true a e⟩
  next e => exact ⟨inv_pos.mpr (by linarith),c.le.trans (a.le.trans b),c.ne,iff_of_false c.not_gt e⟩

theorem maximum8 {L : ℝ} (h : 4 < L) (rev : Bool) :
    IsGreatest (Set.range (fun q : Points8 × Fin 8 => mult8 L rev q.1 q.2)) (L^8) := by
  refine ⟨⟨(.inl (!rev,false,false,0),5),?_⟩,?_⟩
  · cases rev <;> rfl
  · rintro _ ⟨⟨p,i⟩,rfl⟩
    exact (multBounds8 h rev p i).2.1

theorem hyperbolic8 {L : ℝ} (h : 4 < L) (rev : Bool) (p : Points8) :
    ∀ z ∈ spectrum ℂ (oriented (mult8 L rev p) false), ‖z‖ ≠ 1 :=
  hyperbolic_diagonal _ (fun i =>
    ⟨(multBounds8 h rev p i).1,(multBounds8 h rev p i).2.2.1⟩) false

def unstable8 (p : Points8) :=
  (Finset.univ.filter (fun i => expands8 false p i = true)).card

theorem unstableCount8 {L : ℝ} (h : 4 < L) (p : Points8) :
    (Finset.univ.filter (fun i => 1 < mult8 L false p i)).card = unstable8 p := by
  unfold unstable8
  congr 1
  ext i
  simp only [Finset.mem_filter, (multBounds8 h false p i).2.2.2]

theorem saddles8 (period : Bool) :
    unstable8 (.inl (false,period,true,0)) = 1 ∧
    unstable8 (.inl (false,period,false,1)) = 7 := by
  cases period <;> decide

theorem histogram8 (k : Fin 9) :
    (Finset.univ.filter (fun p => unstable8 p = k.val)).card =
      ![5,6,2,2,4,2,3,7,5] k := by
  fin_cases k <;> decide

theorem indexSum8 (n : ℕ) :
    (∑ p : Points8, (-1 : ℤ)^(unstable8 p)) = lefschetz grade8 (action8 false) n := by
  rw [lefschetz8]
  decide

end Shub
