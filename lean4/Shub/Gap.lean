module
public import Shub.Homology
public import Shub.Symbolic

@[expose] public section
noncomputable section
namespace Shub
open Dynamics Set

theorem model_gap (n : ℕ) (hn : 0 < n) :
    coverEntropy (shift n) univ = 0 ∧
    ENNReal.log (spectralRadius ℂ (complexAction^n)) = ↑((n:ℝ)*Real.log lam) ∧
    coverEntropy (shift n) univ < ENNReal.log (spectralRadius ℂ (complexAction^n)) := by
  rw [symbolic_zero, iterate_radius, ENNReal.log_ofReal_of_pos (pow_pos lam_pos n), Real.log_pow]
  have hp : 0 < Real.log lam := Real.log_pos (by linarith [lam_two])
  exact ⟨rfl,rfl,by exact_mod_cast (show 0 < (n:ℝ)*Real.log lam by positivity)⟩

end Shub
