module
public import Shub.Growth
public import Shub.V2Register

@[expose] public section
noncomputable section
namespace Shub
open Set Filter Function MeasureTheory Dynamics
open scoped Topology

variable {X : Type*} [MetricSpace X] {f : X → X} {x : X}

def omegaSet (f : X → X) := {x | ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧ f^[n] y ∈ U}

theorem fixed_returns (hx : f x = x) : x ∈ omegaSet f :=
  fun _ h => ⟨x,mem_of_mem_nhds h,1,one_pos,by simpa [hx] using mem_of_mem_nhds h⟩

theorem reverse_returns (F : X ≃ X) : omegaSet F = omegaSet F.symm := by
  have sub (G : X ≃ X) : omegaSet G ⊆ omegaSet G.symm := by
    intro z hz U hU
    obtain ⟨y,hy,n,hn,h⟩ := hz U hU
    exact ⟨_,h,n,hn, by rw [show G.symm^[n] (G^[n] y) = y from (G.left_inv.iterate n) y]; exact hy⟩
  exact Set.Subset.antisymm (sub F) (sub F.symm)

/-- Local scalar rules on a returning segment. No global monotonicity is needed. -/
theorem local_scalar (hx : x ∈ omegaSet f) (r : X → ℝ) (hr : ContinuousAt r x)
    (g : ℝ → ℝ) (hg : Monotone g) (cg : ContinuousAt g (r x))
    (U : Set X) (hu : U ∈ 𝓝 x)
    (rule : ∀ y ∈ U, ∀ n : ℕ, f^[n] y ∈ U →
      ∀ i < n, r (f^[i+1] y) = g (r (f^[i] y))) :
    g (r x) = r x := by
  have aux (y : X) (hy : y ∈ U) (n : ℕ) (hn : f^[n] y ∈ U) (i : ℕ) (hi : i ≤ n) :
      r (f^[i] y) = g^[i] (r y) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [rule y hy n hn i hi, ih (by omega),iterate_succ_apply']
  have c : ContinuousAt (fun y => g (r y)) x := cg.comp hr
  rcases lt_trichotomy (g (r x)) (r x) with h|h|h
  · obtain ⟨a,ha,hb⟩ := exists_between h
    obtain ⟨y,⟨hy,hl,hu'⟩,n,hn,ret,_,he⟩ := hx
      (U ∩ ({z | g (r z) < a} ∩ {z | a < r z}))
      (inter_mem hu (inter_mem (c.preimage_mem_nhds (gt_mem_nhds ha))
        (hr.preimage_mem_nhds (lt_mem_nhds hb))))
    have b : Antitone (fun i : ℕ => g^[i] (r y)) := by
      apply antitone_nat_of_succ_le
      intro i
      rw [iterate_succ_apply]
      exact (hg.iterate i) (le_trans (le_of_lt hl) (le_of_lt hu'))
    exact False.elim ((show a < r (f^[n] y) from he).not_ge
      ((aux y hy n ret n le_rfl).le.trans ((b (show 1 ≤ n from hn)).trans (le_of_lt hl))))
  · exact h
  · obtain ⟨a,ha,hb⟩ := exists_between h
    obtain ⟨y,⟨hy,hl,hu'⟩,n,hn,ret,_,he⟩ := hx
      (U ∩ ({z | a < g (r z)} ∩ {z | r z < a}))
      (inter_mem hu (inter_mem (c.preimage_mem_nhds (lt_mem_nhds hb))
        (hr.preimage_mem_nhds (gt_mem_nhds ha))))
    have b : Monotone (fun i : ℕ => g^[i] (r y)) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [iterate_succ_apply]
      exact (hg.iterate i) (le_trans (le_of_lt hu') (le_of_lt hl))
    exact False.elim ((show r (f^[n] y) < a from he).not_ge
      ((le_of_lt hl).trans ((b (show 1 ≤ n from hn)).trans (aux y hy n ret n le_rfl).ge)))

theorem same_sheet {a b a' b' : ℝ} {j : ℤ} (low : -20 ≤ b-a) (high : b-a ≤ 450)
    (near : |b'-a'| < 100) (shift : b-a = b'-a'+600*j) : j = 0 := by
  rw [abs_lt] at near
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  · have : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith

theorem cluster_returns (x : X) {p : X} {φ : ℕ → ℕ} (inc : StrictMono φ)
    (lim : Tendsto (fun i => f^[φ i] x) atTop (𝓝 p)) : p ∈ omegaSet f := by
  intro U h
  obtain ⟨i,hi⟩ := eventually_atTop.1 (lim.eventually h)
  refine ⟨_,hi i le_rfl,φ (i+1)-φ i,Nat.sub_pos_of_lt (inc (by omega)),?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel (inc.monotone (by omega))]
  exact hi _ (by omega)

variable [CompactSpace X]

theorem eventually_near (x : X) {U : Set X} (op : IsOpen U) (cover : omegaSet f ⊆ U) :
    ∀ᶠ n : ℕ in atTop, f^[n] x ∈ U := by
  by_contra h
  obtain ⟨φ,inc,hφ⟩ := Nat.exists_strictMono_subsequence
    (frequently_atTop'.mp (show ∃ᶠ n : ℕ in atTop, f^[n] x ∉ U by
      rw [Filter.Frequently]; simpa only [not_not] using h))
  obtain ⟨p,hp,ψ,hψ,lim⟩ := op.isClosed_compl.isCompact.tendsto_subseq
    (x := fun n => f^[φ n] x) hφ
  exact hp (cover (cluster_returns x (inc.comp hψ) lim))

theorem orbit_converges (hf : Continuous f) (finite : (omegaSet f).Finite)
    (fixed : ∀ p ∈ omegaSet f, f p = p) (x : X) :
    ∃ p, f p = p ∧ Tendsto (fun n => f^[n] x) atTop (𝓝 p) := by
  obtain ⟨p,φ,inc,lim⟩ := CompactSpace.tendsto_subseq (fun n => f^[n] x)
  have fp := fixed p (cluster_returns x inc lim)
  have cl := (finite.sdiff (t := {p})).isClosed
  obtain ⟨U,V,ou,ov,pu,sv,dis⟩ := normal_separation
    (isClosed_singleton (x := p)) cl (by simp)
  have up := pu (mem_singleton p)
  have cov (W : Set X) (pw : p ∈ W) : omegaSet f ⊆ W ∪ V := by
    intro q hq
    by_cases e : q = p
    · exact .inl (e.symm ▸ pw)
    · exact .inr (sv ⟨hq,e⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_near x ((ou.inter (ou.preimage hf)).union ov)
    (cov _ ⟨up,show f p ∈ U by rwa [fp]⟩))
  obtain ⟨j,hj,hj'⟩ := ((lim.eventually (ou.mem_nhds up)).and
    (inc.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  have stay : ∀ᶠ n : ℕ in atTop, f^[n] x ∈ U := by
    apply eventually_atTop.2
    refine ⟨φ j, fun n hn => ?_⟩
    induction n,hn using Nat.le_induction with
    | base => exact hj
    | succ n hn ih =>
      rw [iterate_succ_apply']
      exact ((hN n (hj'.trans hn)).resolve_right (Set.disjoint_left.mp dis ih)).2
  refine ⟨p,fp,tendsto_def.2 ?_⟩
  intro W hw
  obtain ⟨O,sub,op,pO⟩ := mem_nhds_iff.mp hw
  filter_upwards [stay,eventually_near x (op.union ov) (cov O pO)] with i hi ho
  exact sub (ho.resolve_right (Set.disjoint_left.mp dis hi))

variable [MeasurableSpace X] [BorelSpace X]

theorem supported_returns (fixed : ∀ p ∈ omegaSet f, f p = p) : fixedMass f := by
  intro μ _ h
  filter_upwards [h.conservative.ae_frequently_mem_of_mem_nhds] with p hp
  apply fixed
  intro U hU
  obtain ⟨n,hn,hpos⟩ := ((hp U hU).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨p,mem_of_mem_nhds hU,n,hpos,hn⟩

variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] {D : ∀ x, E x →L[ℝ] E (f x)}

def squareData (f : X → X) (D : ∀ x, E x →L[ℝ] E (f x)) (L : ℝ) : Prop :=
  Continuous (fun x => ‖D x‖) ∧ (∀ x, 0 < ‖D x‖) ∧
  (∀ x, f x = x → ‖D x‖ ≤ max (L^(2)) ((1+256*L^2)/L)) ∧
  ∃ (p : X) (v : ∀ x, E x), f p = p ∧ ‖v p‖ = 1 ∧ D p (v p) = L^(2) • v (f p)

theorem square_rate (hf : Continuous f) (pin : fixedMass f) {L : ℝ}
    (hl : 257 ≤ L) (data : squareData f D L) :
    Tendsto (rate f D) atTop (𝓝 (Real.log (L^(2)))) := by
  obtain ⟨cont,pos,bound,p,v,fix,unit,line⟩ := data
  let M := L^(2)
  have lp : 0 < L := by linarith
  have hm : 0 < M := by unfold M; positivity
  have u := (stalled_inverse (by linarith : 2 ≤ L) 0).1
  have w : 257*L ≤ L^2 := by nlinarith
  have hb (x : X) (h : f x = x) : Real.log ‖D x‖ ≤ Real.log M :=
    Real.log_le_log (pos x) ((bound x h).trans (max_le le_rfl (u.trans w)))
  have est (a : ℝ) (ha : Real.log M < a) :
      ∀ᶠ n : ℕ in atTop, Real.log M ≤ rate f D n ∧ rate f D n ≤ a := by
    filter_upwards [uniform_average hf pin (cont.log (fun x => (pos x).ne')) hb ha,
      eventually_gt_atTop 0] with n hn hpos
    have np : (0:ℝ) < n := by exact_mod_cast hpos
    let s := range (fun x => ‖transport f D n x‖)
    have upper : Real.exp (n*a) ∈ upperBounds s := by
      rintro _ ⟨x,rfl⟩
      exact (product_bound pos n x).trans (Real.exp_le_exp.mpr (hn x))
    have mem : ‖transport f D n p‖ ∈ s := mem_range_self _
    have lo := (register_line p fix v unit line hm n).trans (le_csSup ⟨_,upper⟩ mem)
    have a₁ := Real.log_le_log (pow_pos hm n) lo
    have a₂ := Real.log_le_log ((pow_pos hm n).trans_le lo) (csSup_le ⟨_,mem⟩ upper)
    rw [Real.log_pow] at a₁
    rw [Real.log_exp] at a₂
    exact ⟨(le_div_iff₀ np).mpr (by rw [mul_comm]; exact a₁),
      (div_le_iff₀ np).mpr (by rw [mul_comm]; exact a₂)⟩
  apply tendsto_order.mpr
  constructor
  · intro b h
    filter_upwards [est _ (lt_add_one (Real.log M))] with n hn
    exact h.trans_le hn.1
  · intro b h
    obtain ⟨a,ha,ha'⟩ := exists_between h
    filter_upwards [est a ha] with n hn
    exact hn.2.trans_lt ha'

theorem finite_dynamics [Nonempty X] (F : X ≃ₜ X)
    (finite : (omegaSet F).Finite) (fixed : ∀ p ∈ omegaSet F, F p = p)
    (A : ∀ x, E x →L[ℝ] E (F x)) (B : ∀ x, E x →L[ℝ] E (F.symm x))
    {H η s : ℝ} (hh : 1 ≤ H) (he : 0 < η) (hs : 1 ≤ s)
    (da : squareData F A (star H η ^ s)) (db : squareData F.symm B (star H η ^ s)) :
    coverEntropy F univ = 0 ∧
    (∀ x, ∃ p, F p = p ∧ Tendsto (fun n => F^[n] x) atTop (𝓝 p)) ∧
    (∀ x, ∃ p, F p = p ∧ Tendsto (fun n => F.symm^[n] x) atTop (𝓝 p)) ∧
    Tendsto (rate F A) atTop (𝓝 (2 * Real.log (star H η)*s)) ∧
    Tendsto (rate F.symm B) atTop (𝓝 (2 * Real.log (star H η)*s)) := by
  have eq : omegaSet F = omegaSet F.symm := reverse_returns F.toEquiv
  have inv : ∀ p ∈ omegaSet F.symm, F.symm p = p := by
    rw [← eq]; exact fun p hp => F.symm_apply_eq.mpr (fixed p hp).symm
  have pin := supported_returns fixed
  obtain ⟨l,_,_,log⟩ := star_gain hh he hs
  rw [← log]
  refine ⟨global_zero F.continuous pin, orbit_converges F.continuous finite fixed,
    fun x => ?_,square_rate F.continuous pin l.le da,
    square_rate F.symm.continuous (supported_returns inv) l.le db⟩
  obtain ⟨p,hp,con⟩ := orbit_converges F.symm.continuous (eq ▸ finite) inv x
  exact ⟨p,(F.symm_apply_eq.mp hp).symm,con⟩

end Shub
