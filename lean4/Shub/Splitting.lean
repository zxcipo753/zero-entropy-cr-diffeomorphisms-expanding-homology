module
public import Shub.Base
public import Mathlib.Algebra.Group.Hom.Basic

@[expose] public section
namespace Shub
open Function

/-- Split the absolute group using the fold and the relative projection.
The short exact sequence is supplied by the topology of the pair. -/
theorem fold_splitting {B M R : Type*} [AddCommGroup B] [AddCommGroup M] [AddCommGroup R]
    (inc : B →+ M) (fold : M →+ B) (q : M →+ R)
    (retract : LeftInverse fold inc)
    (exactness : ∀ x, q x = 0 ↔ ∃ b, inc b = x) (onto : Surjective q)
    (F : M →+ M) (T : B →+ B) (U : R →+ R)
    (left : Semiconj fold F T) (right : Semiconj q F U) :
    ∃ e : M ≃+ B × R, (∀ x, e x = (fold x, q x)) ∧
      Semiconj e F (Prod.map T U) := by
  let p := fold.prod q
  have inj : Injective p := by
    intro x y h
    have z : q (x-y) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd h
    obtain ⟨b, hb⟩ := (exactness _).mp z
    have h0 : b = 0 := by
      rw [← retract b, hb, map_sub, sub_eq_zero]
      exact congrArg Prod.fst h
    exact sub_eq_zero.mp (by rw [← hb, h0, map_zero])
  have sur : Surjective p := by
    rintro ⟨b,r⟩
    obtain ⟨x,rfl⟩ := onto r
    refine ⟨x + inc (b - fold x), Prod.ext ?_ ?_⟩
    · change fold _ = b
      rw [map_add, retract _, add_sub_cancel]
    · change q _ = q x
      rw [map_add, (exactness _).mpr ⟨_,rfl⟩, add_zero]
  exact ⟨AddEquiv.ofBijective p ⟨inj,sur⟩, fun _ => rfl, fun x => Prod.ext (left x) (right x)⟩

end Shub
