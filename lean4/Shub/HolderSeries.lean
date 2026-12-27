module
public import Shub.V2Strip

@[expose] public section
noncomputable section
namespace Shub
open scoped ContDiff ENat

def envelope (D m : ℕ) : ℝ := (D:ℝ)/2 + 205/2 + 3*(m:ℝ)/2
def budget (D : ℕ) (H s C : ℝ) := C * ↑((D+200+171)/2+1) * H^(s * envelope D 0)

theorem discounted {H η s : ℝ} (hh : 1 ≤ H) (he : 0 < η) (hs : 1 ≤ s)
    (D m : ℕ) :
    (star H η ^ s)⁻¹^m * H^(s * envelope D m) ≤
      H^(s * envelope D 0) * (1/2:ℝ)^m := by
  have h : 0 < H := by linarith
  have rat := (star_gain hh he hs).2.2.1.le.trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs)
  rw [Real.rpow_one] at rat
  rw [show s * envelope D m = s * envelope D 0 + (3*s/2)*m by unfold envelope; push_cast; ring,
    Real.rpow_add h, Real.rpow_mul_natCast h.le, mul_left_comm, ← mul_pow, mul_comm _ (H^_),
    ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
    have := (star_gain hh he hs).1
    have : 0 < star H η ^ s := by linarith
    positivity) rat m) (by positivity)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {H η s α L : ℝ}
  {D r : ℕ} {C : ℕ → ℝ} {B : ℕ → ℕ → E → V}

def sharpRow (D : ℕ) (L : ℝ) (B : ℕ → ℕ → E → V) (m : ℕ) :=
  ∑ n ∈ strip D m, L⁻¹^m • B n (m+1)

theorem sharp_smooth (smooth : ∀ n m, ContDiff ℝ ∞ (B n m)) (m : ℕ) :
    ContDiff ℝ ∞ (sharpRow D L B m) := by
  unfold sharpRow
  rw [show (∑ n ∈ strip D m, L⁻¹ ^ m • B n (m+1)) =
      fun x => ∑ n ∈ strip D m, (L⁻¹ ^ m • B n (m+1)) x by ext; rw [Finset.sum_apply]]
  exact ContDiff.sum (f := fun i => L⁻¹ ^ m • B i (m+1)) (s := strip D m)
    fun n _ => (smooth n _).const_smul _

def stripJets (D r : ℕ) (H : ℝ) (C : ℕ → ℝ) (B : ℕ → ℕ → E → V) : Prop :=
  ∀ k ≤ r, ∀ n m, n ∈ strip D m → ∀ x,
    ‖iteratedFDeriv ℝ k (B n (m+1)) x‖ ≤ C k * H^(k*(n+m+2))

theorem from_history (D r : ℕ) {W R : ℝ} {p f : E → E} {w : ℕ → E × E × E → V}
    (hr : 1 < R) (hw : 1 ≤ W) (hp : StepBounds R p) (hf : StepBounds R f)
    (hc : SampleBounds W C w) :
    ∃ A : ℕ → ℝ, (∀ i, 0 ≤ A i) ∧ stripJets D r (W*R) A (channel p f w) := by
  obtain ⟨A,a,b⟩ := channel_jets hr hw hp hf hc (D+201) r
  refine ⟨A,a,fun k hk n m hn => b k hk n m ?_⟩
  rw [strip_iff] at hn
  simp only [wedge,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · constructor <;> nlinarith [hn.1, hn.2.1]
  · rw [Nat.add_mul, Nat.mul_add 201]; omega

theorem sharp_jet (hh : 1 ≤ H) (hl : 0 < L) (hc : ∀ i, 0 ≤ C i)
    (smooth : ∀ n m, ContDiff ℝ ∞ (B n m)) (jets : stripJets D r H C B)
    (k m : ℕ) (hk : k ≤ r) (x : E) :
    ‖iteratedFDeriv ℝ k (sharpRow D L B m) x‖ ≤
      (C k * ↑((D+200+171)/2+1)) * (L⁻¹^m * H^((k:ℝ)*envelope D m)) := by
  have h : 0 < H := by linarith
  have c := hc k
  have sm (n : ℕ) : ContDiffAt ℝ k (B n (m+1)) x :=
    ((smooth n _).of_le (by simp)).contDiffAt
  unfold sharpRow
  rw [iteratedFDeriv_sum_apply (f := fun i => L⁻¹ ^ m • B i (m+1))
    (fun i _ => (sm i).const_smul _)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ strip D m, C k * (L⁻¹^m * H^((k:ℝ)*envelope D m)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [iteratedFDeriv_const_smul_apply (sm n),norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity),mul_left_comm (C k)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (jets k hk n m hn x).trans (mul_le_mul_of_nonneg_left ?_ c)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hh
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have a : 2*(n:ℝ) ≤ m+1+((D:ℝ)+200) := by exact_mod_cast ((strip_iff _ _ _).mp hn).2.1
      unfold envelope
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (C k)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast strip_width D m) c) (by positivity)

theorem interpolate {A T : ℝ} (ha : 0 < α) (hb : α < 1) (a : 0 ≤ A) (b : 0 ≤ T)
    {g : E → V} (sm : ContDiff ℝ ∞ g) (k : ℕ)
    (lo : ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ A)
    (hi : ∀ x, ‖iteratedFDeriv ℝ (k+1) g x‖ ≤ T) (x y : E) :
    ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤
      (2*A)^(1-α) * T^α * ‖x-y‖^α := by
  let d := ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖
  have l : d ≤ 2*A := (norm_sub_le ..).trans (by linarith [lo x,lo y])
  have u : d ≤ T * ‖x-y‖ :=
    (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := iteratedFDeriv ℝ k g)
      (fun z _ => sm.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast (show (k:ℕ∞) < ⊤ from WithTop.coe_lt_top k)) z)
      (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hi z) (Set.mem_univ y) (Set.mem_univ x)
  have dp : 0 ≤ d := norm_nonneg _
  have e := mul_le_mul (Real.rpow_le_rpow dp l (sub_nonneg.mpr hb.le))
    (Real.rpow_le_rpow dp u ha.le) (by positivity) (by positivity)
  rwa [← Real.rpow_add_of_nonneg dp (by linarith) ha.le,sub_add_cancel,Real.rpow_one,
    Real.mul_rpow b (norm_nonneg _),← mul_assoc] at e

theorem strip_regular [CompleteSpace V] {k : ℕ}
    (hh : 1 ≤ H) (he : 0 < η) (hs : 1 ≤ s) (hk : (k:ℝ) ≤ s)
    (hc : ∀ i, 0 ≤ C i) (smooth : ∀ n m, ContDiff ℝ ∞ (B n m))
    (jets : stripJets D k H C B) :
    let rowFn := sharpRow D (star H η ^ s) B
    ContDiff ℝ k (fun x => ∑' m, rowFn m x) ∧
      ∀ x, HasSum (fun m => iteratedFDeriv ℝ k (rowFn m) x)
        (iteratedFDeriv ℝ k (fun z => ∑' m, rowFn m z) x) := by
  let v := fun i m => budget D H s (C i) * (1/2:ℝ)^(m:ℕ)
  have sv (i : ℕ) (_ : (i:ℕ∞) ≤ k) : Summable (v i) :=
    summable_geometric_two.mul_left _
  have h : 0 < H := by linarith
  have l : 0 < star H η ^ s := by linarith [(star_gain hh he hs).1]
  have b (i m : ℕ) (x : E) (hi : (i:ℕ∞) ≤ k) :
      ‖iteratedFDeriv ℝ i (sharpRow D (star H η ^ s) B m) x‖ ≤ v i m := by
    have a : i ≤ k := by exact_mod_cast hi
    refine (sharp_jet hh l hc smooth jets i m a x).trans ?_
    have c := hc i
    unfold v budget
    rw [mul_assoc (C i * _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (discounted hh he hs D m)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr a).trans hk)
        (by unfold envelope; positivity))) (by positivity)
  have sm : ∀ m, ContDiff ℝ k (sharpRow D (star H η ^ s) B m) :=
    fun m => (sharp_smooth smooth m).of_le (by simp)
  refine ⟨contDiff_tsum (N := (k:ℕ∞)) sm sv b, fun x => ?_⟩
  rw [iteratedFDeriv_tsum_apply sm sv b (le_refl (k:ℕ∞))]
  exact (Summable.of_norm_bounded (sv k le_rfl) (fun m => b k m x le_rfl)).hasSum

theorem strip_holder [CompleteSpace V] {k : ℕ} (hk : 1 ≤ k)
    (hh : 1 ≤ H) (he : 0 < η) (ha : 0 < α) (hb : α < 1)
    (hc : ∀ i, 0 ≤ C i) (smooth : ∀ n m, ContDiff ℝ ∞ (B n m))
    (jets : stripJets D (k+1) H C B) :
    let rowFn := sharpRow D (star H η ^ ((k:ℝ)+α)) B
    let g := fun x => ∑' m, rowFn m x
    ContDiff ℝ k g ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x y,
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ K * ‖x-y‖^α := by
  let t := (k:ℝ)+α
  have ht : 1 ≤ t := by unfold t; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have h : 0 < H := by linarith
  let G := star H η ^ t
  have l : 0 < G := by unfold G; linarith [(star_gain hh he ht).1]
  have j : stripJets D k H C B := fun i hi => jets i (by omega)
  obtain ⟨ck,lim⟩ := strip_regular hh he ht (by unfold t; linarith : (k:ℝ) ≤ t) hc smooth j
  let A := fun i => C i * (↑((D+200+171)/2+1) : ℝ)
  have ap (i) : 0 ≤ A i := by have := hc i; unfold A; positivity
  let M := (2*A k)^(1-α) * (A (k+1))^α
  have mp : 0 ≤ M := by have := ap k; have := ap (k+1); unfold M; positivity
  refine ⟨ck,2*(M*H^(t*envelope D 0)),by positivity,fun x y => ?_⟩
  have bound (m : ℕ) :
      ‖iteratedFDeriv ℝ k (sharpRow D G B m) x - iteratedFDeriv ℝ k (sharpRow D G B m) y‖ ≤
        (M*H^(t*envelope D 0) * ‖x-y‖^α) * (1/2:ℝ)^m := by
    have a := ap k
    have b := ap (k+1)
    refine (interpolate ha hb (A := A k * (G⁻¹^m * H^((k:ℝ)*envelope D m)))
      (T := A (k+1) * (G⁻¹^m * H^((↑(k+1:ℕ):ℝ)*envelope D m)))
      (by positivity) (by positivity) (sharp_smooth smooth m) k
      (sharp_jet hh l hc smooth jets _ _ (by omega))
      (sharp_jet hh l hc smooth jets _ _ le_rfl) x y).trans ?_
    have eq : (2*(A k * (G⁻¹^m * H^((k:ℝ)*envelope D m))))^(1-α) *
        (A (k+1) * (G⁻¹^m * H^((↑(k+1:ℕ):ℝ)*envelope D m)))^α =
        M * (G⁻¹^m * H^(t*envelope D m)) := by
      rw [← mul_assoc 2, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow b (by positivity),Real.mul_rpow (by positivity : 0 ≤ G⁻¹^m) (by positivity),
        Real.mul_rpow (by positivity : 0 ≤ G⁻¹^m) (by positivity),
        ← Real.rpow_mul h.le, ← Real.rpow_mul h.le]
      have eq1 : (G⁻¹^m)^(1-α) * (G⁻¹^m)^α = G⁻¹^m := by
        rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      have eq2 : H^((k:ℝ)*envelope D m*(1-α)) * H^((↑(k+1:ℕ):ℝ)*envelope D m*α) =
          H^(t*envelope D m) := by
        rw [← Real.rpow_add h]; congr 1; unfold t; push_cast; ring
      unfold M
      conv => rhs; rw [← eq2, ← eq1]
      ring
    rw [eq, mul_right_comm (M * _) _ ((1/2:ℝ)^m),mul_assoc M (H^_)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (discounted hh he ht D m) mp) (by positivity)
  have sum := (lim x).sub (lim y)
  have u := hasSum_geometric_two.mul_left (M*H^(t*envelope D 0) * ‖x-y‖^α)
  have n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound u.summable
  rw [← sum.tsum_eq]
  exact (norm_tsum_le_tsum_norm n).trans ((n.tsum_le_tsum bound u.summable).trans
    (by rw [u.tsum_eq]; exact le_of_eq (by ring)))

end Shub
