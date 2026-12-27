module
public import Shub.V2Strip

@[expose] public section
noncomputable section
namespace Shub
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : ℝ} {S : V → V}

def contract (S : V → V) (a : List (ℝ × Bool)) (x : V) :=
  a.foldl (fun y b => step S b.1 y) x

def debit (a : List (ℝ × Bool)) := 2*a.length + 10*(a.filter Prod.snd).length

theorem dip_bound (hL : 2 ≤ L) (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (a : List (ℝ × Bool))
    (ha : ∀ b ∈ a, |b.1| ≤ L⁻¹^(if b.2 then 12 else 2 : ℕ))
    (x : V) (hx : ‖x‖ ≤ 1) :
    ‖contract S a x‖ ≤ L⁻¹^(debit a) * ‖x‖ := by
  have lp : 0 < L := by linarith
  induction a generalizing x with
  | nil => simp [contract,debit]
  | cons b a ih =>
    let k : ℕ := if b.2 then 12 else 2
    have e : ‖b.1 • x‖ ≤ L⁻¹^k * ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha b (by simp)) (norm_nonneg _)
    have small : ‖b.1 • x‖ ≤ 1/4 := by
      refine e.trans ((mul_le_of_le_one_right (by positivity) hx).trans ?_)
      refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
        (show 2 ≤ k by unfold k; split <;> decide)).trans ?_
      exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hL) 2).trans (by norm_num)
    have count : debit (b::a) = debit a + k := by
      cases h : b.2 <;> simp [debit,k,h] <;> omega
    change ‖contract S a (S (b.1 • x))‖ ≤ _
    rw [hs _ small, count, pow_add, mul_assoc]
    exact (ih (fun c hc => ha c (by simp [hc])) _ (by linarith)).trans
      (mul_le_mul_of_nonneg_left e (by positivity))

theorem v2_delivery (hL : 2 ≤ L) (hs : ∀ v, ‖v‖ ≤ 1/4 → S v = v)
    (a : List (ℝ × Bool)) (g : List ℝ) (m : ℕ)
    (ha : ∀ b ∈ a, |b.1| ≤ L⁻¹^(if b.2 then 12 else 2 : ℕ))
    (dip : 26 ≤ (a.filter Prod.snd).length)
    (hg : ∀ b ∈ g, |b| ≤ L) (len : g.length ≤ 16)
    (upper : m+2 ≤ 2*(a.length+g.length)+171)
    (x B : V) (hx : ‖x‖ ≤ 1) (hB : ‖B‖ ≤ 1/32)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let y := contract S a x
    let z := step S L (g.foldl (fun u v => step S v u) y)
    L^(g.length+(m+2)) * ‖y‖ ≤ L⁻¹^41 ∧
    ‖(step S L)^[m] (step S L (z + L⁻¹^(m+1) • b • B) +
      L⁻¹^m • (1-b) • B) - B‖ ≤ L⁻¹^10 := by
  have hl : 1 ≤ L := by linarith
  have lp : 0 < L := by linarith
  have hd := gain_margin hL
  let y := contract S a x
  have bound : L^(g.length+(m+2)) * ‖y‖ ≤ L⁻¹^41 := by
    have c : g.length+(m+2)+41 ≤ debit a := by unfold debit; omega
    apply le_trans (mul_le_mul_of_nonneg_left ((dip_bound hL hs a ha x hx).trans
      (mul_le_of_le_one_right (by positivity) hx)) (by positivity))
    rw [inv_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
      le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ hl c
  refine ⟨bound,two_writes hL hs m _ B ?_ hB b hb hb'⟩
  have h10 := bound.trans (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hl) (show 10 ≤ 41 by decide))
  have e := reserve hl (show L⁻¹^10 ≤ 1/4 by linarith) hs (g ++ [L])
    (by simp; rintro v (h|rfl); exact hg v h; rw [abs_of_pos lp]) (m+1) y
    (by rw [List.length_append,List.length_singleton,
          show g.length+1+(m+1) = g.length+(m+2) by omega]; exact h10)
  simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using e

/-- At the first boundary crossing a complete passage is possible.
A completed passage obstructs the following first wait. -/
theorem signed_excursion (t : ℕ → ℝ) (b : ℝ) (start : t 0 < b)
    (gap : b ≤ t 0 + 200) (unit : ∀ j, t (j+1) ≤ t j + 1)
    (g : ℕ → ℝ → ℝ) (evolve : ∀ j, t (j+1) = g j (t j))
    (mono : ∀ j, Monotone (g j))
    (free : ∀ j a, b-200 ≤ a → a ≤ b →
      (a ≤ b-160 ∨ b-140 ≤ a ∧ a ≤ b-80 ∨ b-60 ≤ a) → g j a = a+1)
    (stop : ∀ i j, i ≤ j → b ≤ t i → t i < b+1 → b+200 ≤ t j →
      t j < b+201 → ∀ k ≥ j, t k ≤ b+245 → t (k+1) ≤ b+245) (k : ℕ) :
    -20 ≤ t k - t 0 ∧ t k - t 0 ≤ 445 := by
  constructor
  · have keep (a : ℝ) (lo : b-200 ≤ a) (init : a ≤ t 0) (width : t 0 ≤ a+20)
        (off : a ≤ b-160 ∨ b-140 ≤ a ∧ a ≤ b-80 ∨ b-60 ≤ a) :
        -20 ≤ t k - t 0 := by
      have hold (j : ℕ) : a ≤ t j := by
        induction j with
        | zero => exact init
        | succ j ih =>
          rw [evolve]
          exact le_trans (by rw [free j a lo (by linarith) off]; linarith) (mono j ih)
      linarith [hold k]
    by_cases f : t 0 ≤ b-160 ∨ b-140 ≤ t 0 ∧ t 0 ≤ b-80 ∨ b-60 ≤ t 0
    · exact keep (t 0) (by linarith) le_rfl (by linarith) f
    push Not at f
    by_cases u : t 0 ≤ b-140
    · exact keep (b-160) (by linarith) (by linarith) (by linarith) (.inl le_rfl)
    · have h := f.2.1 (by linarith)
      exact keep (b-80) (by linarith) (by linarith) (by linarith)
        (.inr (.inl ⟨by linarith,le_rfl⟩))
  by_cases h : b+200 ≤ t k
  · have ex : ∃ i, b ≤ t i := ⟨k,by linarith⟩
    have hi := Nat.find_spec ex
    have hk := Nat.find_min' ex (show b ≤ t k by linarith)
    have u : t (Nat.find ex) < b+1 := by
      cases e : Nat.find ex with
      | zero => linarith
      | succ j =>
        have a := Nat.find_min ex (show j < Nat.find ex by omega)
        linarith [unit j]
    have ex2 : ∃ j, b+200 ≤ t j := ⟨k,h⟩
    have hj := Nat.find_spec ex2
    have jk := Nat.find_min' ex2 h
    have ij := Nat.find_min' ex (show b ≤ t (Nat.find ex2) by linarith)
    have v : t (Nat.find ex2) < b+201 := by
      cases e : Nat.find ex2 with
      | zero => linarith
      | succ j =>
        have a := Nat.find_min ex2 (show j < Nat.find ex2 by omega)
        linarith [unit j]
    have cap (n : ℕ) (hn : Nat.find ex2 ≤ n) : t n ≤ b+245 := by
      induction n,hn using Nat.le_induction with
      | base => linarith
      | succ n hn ih => exact stop _ _ ij hi u hj v n hn ih
    linarith [cap k jk]
  · linarith

end Shub
