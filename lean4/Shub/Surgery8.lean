module
public import Shub.Dim8
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
noncomputable section
namespace Shub

/-- The group presentation after gluing the disk along the clock. -/
abbrev ClockGroup8 := Multiplicative ℤ
def meridian8 : Subgroup ClockGroup8 :=
  Subgroup.closure {Multiplicative.ofAdd (1 : ℤ)}

theorem quotient8 : Subsingleton (ClockGroup8 ⧸ meridian8) := by
  apply kill_generator (QuotientGroup.mk' meridian8) (QuotientGroup.mk'_surjective meridian8)
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Set.mem_singleton _))

/-- Each summand contributes its two middle cells. -/
def factors8 (k : ℕ) :=
  (if k = 2 then 2 else 0) + (if k = 8-2 then 2 else 0) +
  (if k = 3 then 2 else 0) + (if k = 8-3 then 2 else 0)

def cells8 (k : ℕ) :=
  (if k = 0 then 1 else 0) + factors8 k + (if k = 8 then 1 else 0)

def circleProduct8 (b : ℕ → ℕ) (k : ℕ) :=
  b k + if k = 0 then 0 else b (k-1)

def halfRank8 := circleProduct8 (fun k => if k = 0 then 1 else if k = 2 then 2 else 0)
def exteriorRank8 := circleProduct8
  (fun k => if k = 0 then 1 else if k = 2 ∨ k = 5 then 2 else 0)
def fillingRank8 (k : ℕ) := if k = 0 ∨ k = 6 then 1 else 0
def seamRank8 := circleProduct8 fillingRank8

/-- Degree zero is diagonal, the degree-one circle survives in the exterior,
and the six-sphere survives in the filling. -/
def seamImage8 (k : ℕ) := if k = 0 ∨ k = 1 ∨ k = 6 then 1 else 0

def mvRank8 (k : ℕ) :=
  exteriorRank8 k + fillingRank8 k - seamImage8 k +
  if k = 0 then 0 else seamRank8 (k-1) - seamImage8 (k-1)

theorem ranks8 (k : Fin 9) :
    let b := (Finset.univ.filter (fun i : Basis8 => grade8 i = k.val)).card
    b = ![1,0,2,2,0,2,2,0,1] k ∧ b = cells8 k.val ∧ b = mvRank8 k.val ∧
    seamImage8 k.val ≤ seamRank8 k.val ∧
    seamImage8 k.val ≤ exteriorRank8 k.val + fillingRank8 k.val ∧
    halfRank8 k.val + halfRank8 (8-k.val) = b + if k.val = 1 ∨ k.val = 7 then 1 else 0 := by
  fin_cases k <;> decide

theorem totalRank8 : Fintype.card Basis8 = 10 := by simp [Basis8,Low8,Bit]

/-- The integral seam map on all four generators in degrees 0,1,6,7.
The target coordinates are E₀,E₁,E₂²,E₃²,E₅²,E₆²,B₀,B₆. -/
def seamMap8 (u : Fin 4 → ℤ) : Fin 12 → ℤ :=
  ![u 0,u 1,0,0,0,0,0,0,0,0,-u 0,-u 2]

def project8 (x : Fin 12 → ℤ) : Fin 9 → ℤ :=
  ![x 0+x 10,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9]

def section8 (x : Fin 9 → ℤ) : Fin 12 → ℤ :=
  ![x 0,0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,0,0]

theorem seamKernel8 (u : Fin 4 → ℤ) :
    seamMap8 u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,neg_eq_zero.mp (congrFun h 11)⟩
  · rintro ⟨a,b,c⟩
    funext i
    fin_cases i <;> simp [seamMap8,a,b,c]

theorem split8 (x : Fin 12 → ℤ) (y : Fin 9 → ℤ) (u : Fin 4 → ℤ) :
    project8 (section8 y) = y ∧ project8 (seamMap8 u) = 0 ∧
    x = section8 (project8 x) + seamMap8 ![-x 10,x 1,-x 11,0] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [project8,section8,seamMap8]

theorem seamExact8 (x : Fin 12 → ℤ) :
    project8 x = 0 ↔ ∃ u, seamMap8 u = x := by
  constructor
  · intro h
    have e := (split8 x 0 0).2.2
    have z : section8 0 = 0 := by funext i; fin_cases i <;> rfl
    rw [h,z,zero_add] at e
    exact ⟨_,e.symm⟩
  · rintro ⟨u,rfl⟩
    exact (split8 0 0 u).2.1

end Shub
