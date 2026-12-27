module
public import Shub.Reflection
public import Shub.Register

@[expose] public section
noncomputable section
namespace Shub
open Function Set

variable {X : Type*}

def glue (ref plus minus : X ≃ X) : X ≃ X :=
  (minus.symm.trans ref).trans plus

theorem glue_inverse (ref plus minus : X ≃ X) :
    (glue ref plus minus).symm = glue ref.symm minus plus := rfl

def corrections (d : ℕ → X ≃ X) : ℕ → X ≃ X
  | 0 => Equiv.refl X
  | n+1 => (corrections d n).trans (d n)

theorem telescope {Y : Type*} (d : ℕ → X ≃ X) (a : ℕ → Y → X)
    (n : ℕ) (h : ∀ j < n, ∀ x, d j (a j x) = a (j+1) x) (x : Y) :
    corrections d n (a 0 x) = a n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change d n (corrections d n (a 0 x)) = _
    rw [ih (fun j hj => h _ (by omega)), h n (by omega)]

theorem glued_halves (ref plus minus : X ≃ X) (P N : Set X)
    (hp : EqOn minus id P) (hn : EqOn plus id N) :
    EqOn (glue ref plus minus) (plus ∘ ref) P ∧
    EqOn (glue ref plus minus).symm (minus ∘ ref.symm) N := by
  constructor
  · intro x hx
    change plus (ref (minus.symm x)) = plus (ref x)
    rw [show minus.symm x = x from minus.symm_apply_eq.mpr (hp hx).symm]
  · intro x hx
    change minus (ref.symm (plus.symm x)) = minus (ref.symm x)
    rw [show plus.symm x = x from plus.symm_apply_eq.mpr (hn hx).symm]

theorem glue_Cr (r : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ref plus minus : E ≃ E)
    (hr : ContDiff ℝ r ref) (hr' : ContDiff ℝ r ref.symm)
    (hp : ContDiff ℝ r plus) (hp' : ContDiff ℝ r plus.symm)
    (hm : ContDiff ℝ r minus) (hm' : ContDiff ℝ r minus.symm) :
    ContDiff ℝ r (glue ref plus minus) ∧ ContDiff ℝ r (glue ref plus minus).symm :=
  ⟨hp.comp (hr.comp hm'), hm.comp (hr'.comp hp')⟩

/-- The register space can be a product, with the two reads composed in order. -/
def passageEquiv {T V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : T → V → X ≃ X) (a : T → ℝ) (ha : ∀ t, 0 < a t)
    (S : V ≃ V) (U : T → X → V) (tick : X → T ≃ T) (base : T → X ≃ X) :
    (T × X × V) ≃ (T × X × V) where
  toFun s :=
    let y := read s.1 s.2.2 s.2.1
    let t := tick y s.1
    (t, base t y, S (a s.1 • s.2.2) + U s.1 y)
  invFun w :=
    let y := (base w.1).symm w.2.1
    let t := (tick y).symm w.1
    let v := (a t)⁻¹ • S.symm (w.2.2 - U t y)
    (t, (read t v).symm y, v)
  left_inv := by
    rintro ⟨t,x,v⟩
    simp [inv_smul_smul₀ (ha t).ne']
  right_inv := by
    rintro ⟨t,x,v⟩
    simp [smul_inv_smul₀ (ha _).ne']

end Shub
