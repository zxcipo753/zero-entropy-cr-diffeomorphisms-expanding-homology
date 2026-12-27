module
public import Shub.Base
public import Shub.Prediction
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Shub
open Function

theorem slack (J c b m : ℕ) (hc : 50 ≤ c) (hb : b ≤ 16)
    (hm : m+1 ≤ J*(c+b+1)) :
    b + (m+1) + 10 ≤ (4*J+100)*c := by
  have h := Nat.mul_le_mul_left J (show c+b+1 ≤ 4*c by omega)
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : V → V} {L δ : ℝ}

def step (S : V → V) (a : ℝ) (v : V) := S (a • v)

/-- A nontrivial contraction immediately enters the linear region. -/
theorem shrink (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) (c : ℕ) (x : V) (hx : ‖x‖ ≤ 1) :
    ‖(step S q)^[c] x‖ ≤ q^c := by
  induction c with
  | zero => simpa
  | succ c ih =>
    have e : ‖q • (step S q)^[c] x‖ ≤ q^(c+1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, pow_succ']
      exact mul_le_mul_of_nonneg_left ih hq
    rw [iterate_succ_apply', step, hs _ (e.trans ((pow_le_of_le_one hq
      (by linarith) (Nat.succ_ne_zero c)).trans hq'))]
    exact e

theorem reserve (hL : 1 ≤ L) (hd : δ ≤ 1/4)
    (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (g : List ℝ) (hg : ∀ a ∈ g, |a| ≤ L) (m : ℕ) (x : V)
    (hx : L^(g.length + m) * ‖x‖ ≤ δ) :
    L^m * ‖g.foldl (fun y a => step S a y) x‖ ≤ δ := by
  induction g generalizing x with
  | nil => simpa using hx
  | cons a g ih =>
    have e : L^(g.length + m) * ‖a • x‖ ≤ δ := by
      rw [List.length_cons, Nat.succ_add, pow_succ, mul_assoc] at hx
      rw [norm_smul, Real.norm_eq_abs]
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hg a (by simp)) (norm_nonneg x)) (by positivity)) hx
    have he := (le_mul_of_one_le_left (norm_nonneg (a • x)) (one_le_pow₀ hL
      (n := g.length + m))).trans (e.trans hd)
    rw [List.foldl_cons, step, hs _ he]
    exact ih (fun b hb => hg b (List.mem_cons_of_mem _ hb)) _ e

/-- The saturator never changes the sum, including on the final gain. -/
theorem boost (hL : 1 ≤ L) (hd : δ + 1/32 ≤ 1/4)
    (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (m : ℕ) (x B : V) (hx : L^m * ‖x‖ ≤ δ) (hB : ‖B‖ ≤ 1/32) :
    (step S L)^[m] (x + (L⁻¹^m) • B) = (L^m) • x + B := by
  have hl : 0 < L := by linarith
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have e : L^m * ‖L • x‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl, ← mul_assoc, ← pow_succ]
      exact hx
    have hu := (le_mul_of_one_le_left (norm_nonneg (L • x)) (one_le_pow₀ hL (n := m))).trans e
    have hv : ‖(L⁻¹^m) • B‖ ≤ 1/32 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ hL))).trans hB
    rw [iterate_succ_apply, step, smul_add, smul_smul, pow_succ' L⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hl.ne', one_mul, hs _ ((norm_add_le _ _).trans
        ((add_le_add hu hv).trans hd)), ih _ e, smul_smul, pow_succ]

def old (S : V → V) (L : ℝ) (J c : ℕ) (g : List ℝ) (x : V) :=
  let y := (step S (L⁻¹^(4*J+100)))^[c] x
  let z := g.foldl (fun u a => step S a u) y
  step S L z

theorem gain_margin (hL : 2 ≤ L) : L⁻¹^10 + 1/32 ≤ 1/4 := by
  have hp : 0 < L := by linarith
  have h := pow_le_pow_left₀ (show 0 ≤ L⁻¹ by positivity) (inv_anti₀
    (show (0:ℝ) < 2 by norm_num) hL) 10
  norm_num at h
  rw [inv_pow]
  linarith

theorem old_bound (hL : 2 ≤ L) (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (J c : ℕ) (g : List ℝ) (m : ℕ) (hc : 50 ≤ c) (hb : g.length ≤ 16)
    (hg : ∀ a ∈ g, |a| ≤ L) (hm : m+1 ≤ J*(c+g.length+1))
    (x : V) (hx : ‖x‖ ≤ 1) :
    L^m * ‖old S L J c g x‖ ≤ L⁻¹^10 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hd := gain_margin hL
  have hd' : L⁻¹^10 ≤ 1/4 := by linarith
  let y := (step S (L⁻¹^(4*J+100)))^[c] x
  let z := g.foldl (fun u a => step S a u) y
  have hq : L⁻¹^(4*J+100) ≤ 1/4 :=
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl)
      (show 10 ≤ 4*J+100 by omega)).trans hd'
  have hy : L^(g.length+(m+1)) * ‖y‖ ≤ L⁻¹^10 := by
    refine (mul_le_mul_of_nonneg_left (shrink hs (by positivity) hq c _ hx)
      (by positivity)).trans ?_
    rw [← pow_mul, inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hl (slack _ _ _ _ hc hb hm)
  have hz : L^(m+1) * ‖z‖ ≤ L⁻¹^10 := reserve hl hd' hs g hg _ y hy
  have hw : L^m * ‖L • z‖ ≤ L⁻¹^10 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← mul_assoc, ← pow_succ]
    exact hz
  have he := (le_mul_of_one_le_left (norm_nonneg (L • z))
    (one_le_pow₀ hl (n := m))).trans (hw.trans hd')
  change L^m * ‖S (L • z)‖ ≤ _
  rw [hs _ he]
  exact hw

/-- The first write follows its gain. After one more gain comes the second
write, followed by m gains without writes. End weights 0 and 1 are allowed. -/
theorem two_writes (hL : 2 ≤ L) (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (m : ℕ) (z B : V) (hz : L^(m+1) * ‖z‖ ≤ L⁻¹^10) (hB : ‖B‖ ≤ 1/32)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ‖(step S L)^[m] (step S L (z + L⁻¹^(m+1) • b • B) +
      L⁻¹^m • (1-b) • B) - B‖ ≤ L⁻¹^10 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hd := gain_margin hL
  have e : L^m * ‖L • z‖ ≤ L⁻¹^10 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← mul_assoc, ← pow_succ]
    exact hz
  have hu := (le_mul_of_one_le_left (norm_nonneg (L • z)) (one_le_pow₀ hl (n := m))).trans e
  have hv : ‖L⁻¹^m • b • B‖ ≤ 1/32 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ hl))).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans hB
  rw [step, smul_add, smul_smul L (L⁻¹^(m+1)), pow_succ' L⁻¹, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul, hs _ ((norm_add_le _ _).trans
      ((add_le_add hu hv).trans hd)), add_assoc, ← smul_add, ← add_smul,
    add_sub_cancel, one_smul, boost hl hd hs m _ B e hB, add_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact e

end Shub
