module
public import Shub.Delivery
public import Shub.Area
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Shub
open Function Dynamics Filter Set
open scoped Topology

def gainBase (J : ℕ) (H ε : ℝ) := 3 + 2 * H^(J+1) + ε^(-1/10 : ℝ)

theorem prescribed_gain (J : ℕ) {H ε : ℝ} (hh : 1 ≤ H) (he : 0 < ε) :
    let L := gainBase J H ε
    2 < L ∧ 2 * H^(J+1) < L ∧ L⁻¹^10 < ε := by
  let d := ε^(-1/10 : ℝ)
  have dp : 0 < d := Real.rpow_pos_of_pos he _
  have h : 0 < H := by linarith
  have h' : 0 < H^(J+1) := by positivity
  change 2 < 3 + 2 * H^(J+1) + d ∧ 2 * H^(J+1) < 3 + 2 * H^(J+1) + d ∧
    (3 + 2 * H^(J+1) + d)⁻¹^10 < ε
  refine ⟨by linarith,by linarith,?_⟩
  have eq : d^10 = ε⁻¹ := by
    unfold d
    rw [← Real.rpow_mul_natCast he.le, show (-1/10:ℝ)*↑(10:ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [inv_pow,inv_lt_comm₀ (by positivity) he,← eq]
  exact pow_lt_pow_left₀ (by linarith) dp.le (by decide)

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def readControl (J : ℕ) (L ε : ℝ) (B : ℕ → ℕ → U → V) : Prop :=
  ∀ S : V → V, (∀ v, ‖v‖ ≤ 1/4 → S v = v) →
  ∀ (c : ℕ) (g : List ℝ) (m p : ℕ), 50 ≤ c → g.length ≤ 16 →
  (∀ u ∈ g, |u| ≤ L) → c+g.length ∈ wedge J (m+1) →
  ∀ (x a : V) (b : ℝ), ‖x‖ ≤ 1 → 0 ≤ b → b ≤ 1 →
  ∀ (T : Finset ℕ) (w : ℕ → ℝ) (code : ℕ → ℕ → V),
  (∀ u ∈ T, 0 ≤ w u) → ∑ u ∈ T, w u = 1 →
  (∀ u ∈ T, ‖code (p+(m+2)-u) u‖ ≤ 1/32) →
  (∀ u ∈ T, ‖code (p+(m+2)-u) u - a‖ ≤ ε) →
  ∀ y z, aligned J p (m+1) B y b T w code → aligned J (p+1) m B z (1-b) T w code →
  ‖(step S L)^[m] (step S L (old S L J c g x + prediction J L B y) +
    prediction J L B z) - a‖ < 2*ε

variable [CompleteSpace V] {p f : U → U} {w : ℕ → U × U × U → V}
  {C : ℕ → ℝ} {W R ε : ℝ}

theorem all_finite_read (J : ℕ) (he : 0 < ε)
    (hR : 1 < R) (hW : 1 ≤ W) (hp : StepBounds R p) (hf : StepBounds R f)
    (hw : SampleBounds W C w) :
    ∃ L : ℝ, L = gainBase J (W*R) ε ∧ 2 < L ∧
      ∀ r : ℕ, 1 ≤ r → ContDiff ℝ r (prediction J (L^r) (channel p f w)) ∧
        readControl J (L^r) ε (channel p f w) := by
  let L := gainBase J (W*R) ε
  obtain ⟨a,b,d⟩ := prescribed_gain J (one_le_mul_of_one_le_of_one_le hW hR.le) he
  refine ⟨L,rfl,a,fun r hr => ⟨all_finite_prediction J hR hW hp hf hw b r hr,?_⟩⟩
  have l : 2 < L := a
  have u : L ≤ L^r := le_self_pow₀ (by linarith) (by omega)
  intro S hs c g m t hc hg hu wedgeHit x z β hx h0 h1 T α code pos mass small close y y' h h'
  apply (smoothed_read (l.le.trans u) hs c g hc hg hu wedgeHit x z hx h0 h1 pos mass
    (t+(m+2)) rfl small close h h').trans_lt
  rw [two_mul]
  exact add_lt_add_left ((pow_le_pow_left₀ (by positivity) (inv_anti₀
    (by linarith : 0 < L) u) 10).trans_lt d) _

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]

/-- One choice of gain and slope. The statement is conditional on local
trapping and linear data for the candidate maps, with no homology functor
or geometrical realization assumed in the conclusion. -/
theorem finite_order_double (J : ℕ) (he : 0 < ε)
    (hR : 1 < R) (hW : 1 ≤ W) (hp : StepBounds R p) (hf : StepBounds R f)
    (hw : SampleBounds W C w) :
    ∃ L c : ℝ, L = gainBase J (W*R) ε ∧ 2 < L ∧ 0 < c ∧
      ∀ r : ℕ, 1 ≤ r → ContDiff ℝ r (prediction J (L^r) (channel p f w)) ∧
      readControl J (L^r) ε (channel p f w) ∧
      ∀ F : X ≃ᵐ X, Continuous F → Continuous F.symm →
      ∀ P N : Set X, P ∪ N = univ → trapping F P → trapping F.symm N →
      ∀ (A : ∀ x, E x →L[ℝ] E (F x)) (B : ∀ x, E x →L[ℝ] E (F.symm x)),
      stallData F A (L^r) J → stallData F.symm B (L^r) J →
      fixedMass F ∧ coverEntropy F univ = 0 ∧
      Tendsto (rate F A) atTop (𝓝 (c*r)) ∧ Tendsto (rate F.symm B) atTop (𝓝 (c*r)) ∧
      coverEntropy F univ < ENNReal.log (spectralRadius ℂ complexAction) := by
  obtain ⟨L,eq,hl,read⟩ := all_finite_read J he hR hW hp hf hw
  obtain ⟨c,pos,growth⟩ := gain_growth J hl
  refine ⟨L,c,eq,hl,pos,fun r hr => ⟨(read r hr).1,(read r hr).2,?_⟩⟩
  intro F hF hi P N cover plus minus A B da db
  have h : 2 ≤ L^r := hl.le.trans (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨pin,zero,ra,rb⟩ := double_rates F hF hi P N cover plus minus A B h da db
  rw [(growth r hr).2] at ra rb
  refine ⟨pin,zero,ra,rb,?_⟩
  rw [zero,total_radius,ENNReal.log_ofReal_of_pos lam_pos]
  exact_mod_cast (Real.log_pos (by linarith [lam_two] : 1 < lam))

end Shub
