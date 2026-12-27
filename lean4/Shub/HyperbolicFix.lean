module
public import Shub.Returns
public import Shub.Surgery14

@[expose] public section
noncomputable section
namespace Shub
open Set Function Filter Matrix Polynomial
open scoped Topology

/-- Each instruction period has two roots in each wait. A register in
the second wait can be zero or either one of the two axial points. -/
abbrev WaitState := Unit ⊕ (Bool → Fin 3)
abbrev PoleList := Fin 3 × Bool × WaitState
abbrev DoubleList := Bool × Bool × PoleList
abbrev FilledList := ((Bool ⊕ Unit) × PoleList) ⊕ Bool

def clockBump (u : ℝ) :=
  if |u| < 1 then Real.exp (1/3 - u^2/(1-u^2)) else 0

theorem clock_roots (u : ℝ) : clockBump u = 1 ↔ u = -1/2 ∨ u = 1/2 := by
  constructor
  · unfold clockBump
    split
    next h =>
      rw [Real.exp_eq_one_iff,sub_eq_zero]
      intro e
      have h0 : 0 < 1-u^2 := by nlinarith [abs_lt.mp h |>.1,abs_lt.mp h |>.2]
      have eq := (eq_div_iff h0.ne').mp e
      have prod : (u - -1/2)*(u - 1/2) = 0 := by nlinarith
      simpa only [mul_eq_zero, sub_eq_zero] using prod
    next => norm_num
  · rintro (rfl|rfl) <;> norm_num [clockBump]

theorem point_counts : Fintype.card PoleList = 60 ∧ Fintype.card DoubleList = 240 ∧
    Fintype.card FilledList = 182 := by
  simp [DoubleList,FilledList,PoleList,WaitState]

abbrev Tangent := Unit ⊕ Fin 7 ⊕ (Bool × Fin 3)

def regMult (L ρ : ℝ) (state : Fin 3) (i : Fin 3) : ℝ :=
  if state = 0 then L else if i = 0 then ρ else
    if state = 1 then Real.exp 1 else Real.exp (-1)

def poleMult (L ρ : ℝ) (p : PoleList) : Tangent → ℝ
  | .inl _ => if p.2.1 then 53/45 else 37/45
  | .inr (.inl _) => if p.2.2.isLeft then 1/4 else 2
  | .inr (.inr (b,i)) => match p.2.2 with
    | .inl _ => L⁻¹^2
    | .inr v => regMult L ρ (v b) i

def capMult (b : Bool) (i : Fin 14) : ℝ :=
  if i.val < 2 then 1/4 else if b then Real.exp 1 else Real.exp (-1)

theorem pole_off_unit {L ρ : ℝ} (hl : 257 ≤ L) (hr : 0 < ρ) (hu : ρ < 1)
    (p : PoleList) (i : Tangent) : 0 < poleMult L ρ p i ∧ poleMult L ρ p i ≠ 1 := by
  have lp : 0 < L := by linarith
  have l : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have q := pow_lt_one₀ (by positivity : 0 ≤ L⁻¹) l (by decide : (2:ℕ) ≠ 0)
  rcases i with i | i | ⟨b,i⟩
  · simp only [poleMult]; split <;> norm_num
  · simp only [poleMult]; split <;> norm_num
  · rcases p with ⟨j,t,u|v⟩
    · exact ⟨by change 0 < L⁻¹^2; positivity,q.ne⟩
    · change 0 < regMult L ρ (v b) i ∧ regMult L ρ (v b) i ≠ 1
      unfold regMult
      split_ifs
      · exact ⟨lp, by linarith⟩
      · exact ⟨hr,hu.ne⟩
      · exact ⟨Real.exp_pos _, (Real.one_lt_exp_iff.mpr one_pos).ne'⟩
      · exact ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (by norm_num)).ne⟩

theorem cap_off_unit (b : Bool) (i : Fin 14) : 0 < capMult b i ∧ capMult b i ≠ 1 := by
  unfold capMult
  split_ifs
  · norm_num
  · exact ⟨Real.exp_pos _, (Real.one_lt_exp_iff.mpr one_pos).ne'⟩
  · exact ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (by norm_num)).ne⟩

def oriented {I : Type} [DecidableEq I] (v : I → ℝ) (rev : Bool) :=
  diagonal (fun i => ((if rev then (v i)⁻¹ else v i : ℝ) : ℂ))

theorem hyperbolic_diagonal {I : Type} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (h : ∀ i, 0 < v i ∧ v i ≠ 1) (rev : Bool)
    (z : ℂ) (hz : z ∈ spectrum ℂ (oriented v rev)) : ‖z‖ ≠ 1 := by
  rw [oriented, mem_spectrum_iff_isRoot_charpoly, charpoly_diagonal, IsRoot.def] at hz
  simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero] at hz
  obtain ⟨i,_,rfl⟩ := hz
  obtain ⟨a,b⟩ := h i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by split <;> positivity)]
  split <;> simpa using b

def uLabel (j : Fin 3) : PoleList := (j,true,.inl ())
def wLabel (j : Fin 3) : PoleList := (j,false,.inr (fun _ => 0))

theorem saddle_dimensions {L : ℝ} (h : 257 ≤ L) (ρ : ℝ) (j : Fin 3) :
    (Finset.univ.filter (fun i => 1 < poleMult L ρ (uLabel j) i)).card = 1 ∧
    (Finset.univ.filter (fun i => 1 < poleMult L ρ (wLabel j) i)).card = 13 := by
  have u : (Finset.univ.filter (fun i => 1 < poleMult L ρ (uLabel j) i)) =
      {Sum.inl ()} := by
    ext i
    have a : L⁻¹^2 < 1 := pow_lt_one₀ (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ (by linarith)) (by decide)
    rcases i with i|i|⟨b,i⟩ <;> norm_num [uLabel,poleMult,show (L^2)⁻¹ ≤ 1 by simpa using a.le]
  have w : (Finset.univ.filter (fun i => 1 < poleMult L ρ (wLabel j) i)) =
      Finset.univ.erase (Sum.inl ()) := by
    ext i
    have a : 1 < L := by linarith
    rcases i with i|i|⟨b,i⟩ <;> norm_num [wLabel,poleMult,regMult,a]
  rw [u,w,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Tangent]

variable {X : Type*} [MetricSpace X] {f : X → X}

/-- The carrier C can be left only by entering the forward invariant exit A.
The scalar update is required on C, including points that never return. -/
def scalarChart (f : X → X) (x : X) (r : X → ℝ) (g : ℝ → ℝ) :=
  ContinuousAt r x ∧ Monotone g ∧ ContinuousAt g (r x) ∧
  ∃ C A : Set X, C ∈ 𝓝 x ∧ Disjoint C A ∧ MapsTo f A A ∧
    MapsTo f C (C ∪ A) ∧ ∀ y ∈ C, r (f y) = g (r y)

theorem chart_pins {x : X} {r : X → ℝ} {g : ℝ → ℝ}
    (h : scalarChart f x r g) (hx : x ∈ omegaSet f) : g (r x) = r x := by
  obtain ⟨cr,m,cg,C,A,hc,dis,inv,leave,rule⟩ := h
  refine local_scalar hx r cr g m cg C hc ?_
  intro y hy n hn i hi
  have stay (j : ℕ) (hj : j ≤ n) : f^[j] y ∈ C := by
    induction j with
    | zero => exact hy
    | succ j ih =>
      rw [iterate_succ_apply']
      apply (leave (ih (by omega))).resolve_right
      intro he
      have e := inv.iterate (n-(j+1)) he
      rw [← iterate_succ_apply' f j y,← iterate_add_apply,Nat.sub_add_cancel hj] at e
      exact Set.disjoint_left.mp dis hn e
  rw [iterate_succ_apply']
  exact rule _ (stay i hi.le)

/-- A strict height increase at x suffices even when the angular time varies. -/
theorem height_pins {x : X} (hx : x ∈ omegaSet f) (hf : Continuous f)
    (r : X → ℝ) (hr : Continuous r) (C A : Set X) (hc : C ∈ 𝓝 x)
    (dis : Disjoint C A) (inv : MapsTo f A A) (leave : MapsTo f C (C ∪ A))
    (up : ∀ y ∈ C, r y ≤ r (f y)) : r (f x) = r x := by
  apply le_antisymm _ (up x (mem_of_mem_nhds hc))
  by_contra! h
  obtain ⟨a,l,u⟩ := exists_between h
  obtain ⟨y,⟨hy,_,h1⟩,n,hn,ret,h2,_⟩ := hx
    (C ∩ ({z | r z < a} ∩ {z | a < r (f z)}))
    (inter_mem hc (inter_mem (hr.continuousAt.preimage_mem_nhds (gt_mem_nhds l))
      ((hr.comp hf).continuousAt.preimage_mem_nhds (lt_mem_nhds u))))
  have grow (j : ℕ) (hj : j ≤ n) :
      f^[j] y ∈ C ∧ (0 < j → a < r (f^[j] y)) := by
    induction j with
    | zero => exact ⟨hy,by omega⟩
    | succ j ih =>
      obtain ⟨p,q⟩ := ih (by omega)
      rw [iterate_succ_apply']
      constructor
      · apply (leave p).resolve_right
        intro e
        have bad := inv.iterate (n-(j+1)) e
        rw [← iterate_succ_apply' f j y,← iterate_add_apply,Nat.sub_add_cancel hj] at bad
        exact Set.disjoint_left.mp dis ret bad
      · intro _
        cases j with
        | zero => exact h1
        | succ j => exact (q (by omega)).trans_le (up _ p)
  exact (grow n le_rfl).2 hn |>.not_ge (le_of_lt h2)

end Shub
