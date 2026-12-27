module
public import Shub.Empirical

@[expose] public section
noncomputable section
namespace Shub
open Filter Dynamics ExpGrowth Set Function
open scoped ENNReal Uniformity
variable {X : Type*} [MetricSpace X] {f : X → X} {m k : ℕ}

def jump (k : ℕ) (u : Bool) := if u then 1 else k

def itinerary (f : X → X) (c : X → Fin m) (k : ℕ) (bad : X → Bool) :
    (d : ℕ) → X → Fin d → Bool × Fin m
  | 0, _ => Fin.elim0
  | d+1, x => Fin.cons (bad x,c x)
      (itinerary f c k bad d (f^[jump k (bad x)] x))

omit [MetricSpace X] in
/-- A short block consumes at least k units by its first charge. A long
block consumes k units of time even when the charge vanishes. -/
theorem spend {φ : X → ℝ} {x : X} {n d t : ℕ}
    (cost : k ≤ (t:ℝ) + birkhoffSum f φ t x)
    (budget : (n:ℝ) + birkhoffSum f φ n x ≤ k*((d:ℝ)+1)) (ht : t ≤ n) :
    ((n-t:ℕ):ℝ) + birkhoffSum f φ (n-t) (f^[t] x) ≤ (k:ℝ)*d := by
  have e := birkhoffSum_add_right_apply f φ t (n-t) x
  rw [Nat.add_sub_of_le ht] at e
  rw [Nat.cast_sub ht]
  linarith

theorem decode {c : X → Fin m} {ε : ℝ} (hc : ∀ x y, c x = c y → dist x y < ε/3)
    {φ : X → ℝ} (hp : ∀ x, 0 ≤ φ x) (bad : X → Bool)
    (charge : ∀ x, bad x = true → (k:ℝ) ≤ φ x)
    (slow : ∀ x, bad x = false → ∀ i < k, dist (f^[i] x) x < ε/3)
    (d n : ℕ) (x y : X) (budget : (n:ℝ) + birkhoffSum f φ n x ≤ (k:ℝ)*d)
    (eq : itinerary f c k bad d x = itinerary f c k bad d y) :
    ∀ i < n, dist (f^[i] x) (f^[i] y) < ε := by
  induction d generalizing x y n with
  | zero =>
    intro i hi
    have h : 0 ≤ birkhoffSum f φ n x := Finset.sum_nonneg fun _ _ => hp _
    have h' : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
    simp at budget
    linarith
  | succ d ih =>
    have e := congrFun eq 0
    simp only [itinerary, Fin.cons_zero, Prod.mk.injEq] at e
    let t := jump k (bad x)
    have tail : itinerary f c k bad d (f^[t] x) = itinerary f c k bad d (f^[t] y) := by
      funext j
      simpa only [itinerary, Fin.cons_succ, ← e.1] using congrFun eq j.succ
    intro i hi
    by_cases hit : i < t
    · have h := hc _ _ e.2
      cases a : bad x with
      | true =>
        have : i = 0 := by simpa [t,jump,a] using hit
        subst i
        simp only [iterate_zero_apply]
        linarith [show 0 ≤ dist x y from dist_nonneg]
      | false =>
        have lt : i < k := by simpa [t,jump,a] using hit
        have u := slow x a i lt
        have v := slow y (e.1.symm.trans a) i lt
        linarith [dist_triangle (f^[i] x) x (f^[i] y), dist_triangle_right x (f^[i] y) y]
    have cost : (k:ℝ) ≤ (t:ℝ) + birkhoffSum f φ t x := by
      cases a : bad x with
      | false =>
        have : t = k := by simp [t,jump,a]
        rw [this]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hp _)
      | true =>
        have : t = 1 := by simp [t,jump,a]
        rw [this]
        simpa [birkhoffSum] using (charge x a).trans (le_add_of_nonneg_left zero_le_one)
    rw [Nat.cast_succ] at budget
    have z := ih (n-t) _ _ (spend cost budget (by omega)) tail (i-t) (by omega)
    rwa [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega)] at z

variable [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

theorem block_cover (hf : Continuous f) (pin : fixedMass f)
    (U : SetRel X X) (hu : U ∈ 𝓤 X) :
    ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
      coverMincard f univ U n ≤ ↑(M^(2*n/k+1)) := by
  obtain ⟨ε,he,sub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨m,c,hc⟩ := mesh X (ε/3) (by positivity)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hm := (c x₀).pos
  refine ⟨2*m,by positivity,fun k hk => ?_⟩
  let φ (x : X) := ∑ i ∈ Finset.range k, dist (f^[i] x) x * (k:ℝ) / (ε/3)
  have cont : Continuous φ := by
    unfold φ
    exact continuous_finsetSum _ fun i _ =>
      (((hf.iterate i).dist continuous_id).mul continuous_const).div_const _
  have hp (x : X) : 0 ≤ φ x := Finset.sum_nonneg fun _ _ => by positivity
  have fix (x : X) (e : f x = x) : φ x ≤ 0 := by
    simp [φ, iterate_fixed e]
  let bad (x : X) := decide ((k:ℝ) ≤ φ x)
  have charge (x : X) : bad x = true → (k:ℝ) ≤ φ x := of_decide_eq_true
  have slow (x : X) (a : bad x = false) (i : ℕ) (hi : i < k) :
      dist (f^[i] x) x < ε/3 := by
    have b : φ x < k := lt_of_not_ge (of_decide_eq_false a)
    have s : dist (f^[i] x) x * (k:ℝ) / (ε/3) ≤ φ x :=
      Finset.single_le_sum (f := fun j => dist (f^[j] x) x * (k:ℝ) / (ε/3))
        (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    rw [mul_comm (ε/3)]
    exact (div_lt_iff₀ (by positivity)).mp (s.trans_lt b)
  filter_upwards [uniform_average hf pin cont fix (show (0:ℝ) < 1 by norm_num)] with n hn
  let d := 2*n/k+1
  have eq : Fintype.card (Fin d → Bool × Fin m) = (2*m)^d := by simp
  rw [← eq]
  apply cover_of_code _ _ _ (itinerary f c k bad d)
  intro x y e
  have size : (2:ℝ)*n < k*(d:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ (2*n) hk
  exact mem_dynEntourage.mpr fun i hi => sub (decode hc hp bad charge slow d n x y
    (by linarith [hn x]) e i hi)

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MetricSpace X] in
theorem code_rate {r : ℝ} (hr : 0 < r) (M : ℕ) (hm : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, ((M^(2*n/k+1) : ℕ):ℝ) ≤ (M:ℝ) * Real.exp r ^ n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (2*Real.log M/r))
  obtain ⟨p,q⟩ := max_lt_iff.mp hk
  refine ⟨k, by exact_mod_cast p, fun n => ?_⟩
  push_cast
  rw [pow_succ', ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_lhs => rw [← Real.exp_log (show 0 < (M:ℝ) by positivity), ← Real.exp_nat_mul]
  rw [Real.exp_le_exp]
  have u : ((2*n/k : ℕ):ℝ)*k ≤ 2*n := by exact_mod_cast Nat.div_mul_le_self (2*n) k
  have v := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr).mp q).le
    (Nat.cast_nonneg (2*n/k) : (0:ℝ) ≤ _)
  linarith [mul_le_mul_of_nonneg_right u hr.le]

theorem global_zero (hf : Continuous f) (pin : fixedMass f) :
    coverEntropy f univ = 0 := by
  refine le_antisymm (iSup₂_le fun U hu => ?_) (coverEntropy_nonneg f univ_nonempty)
  obtain ⟨M,hm,cover⟩ := block_cover hf pin U hu
  by_contra! hpos
  obtain ⟨r,hr,hr'⟩ := EReal.lt_iff_exists_real_btwn.mp hpos
  obtain ⟨k,hk,h⟩ := code_rate (show 0 < r by exact_mod_cast hr) M hm
  apply not_le.mpr hr'
  rw [← Real.log_exp r, ← ENNReal.log_ofReal_of_pos (Real.exp_pos r), ← expGrowthSup_pow]
  apply expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top
  filter_upwards [cover k hk] with n hn
  refine (ENat.toENNReal_mono hn).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h n)

end Shub
