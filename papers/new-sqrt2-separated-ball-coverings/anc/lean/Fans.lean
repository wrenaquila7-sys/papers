import Prices
import Walk

/-! The numerical target, the three fan inequalities, and Lemma 4.7. -/
noncomputable section
open Real Finset
namespace P6.Fan

variable (f : Fan)

/-- The parts of Lemma 3.3 used in the proof of Lemma 4.7. -/
structure ByDegree : Prop where
  three : f.n = 3 → ∀ i, f.pay i ≤ f.G₃ i
  four : f.n = 4 → ∀ i, f.marked i = false → f.pay i ≤ f.G₄ i
  six : f.n = 6 → ∀ i, f.marked i = false → f.pay i ≤ f.G₆ i
  high : 7 ≤ f.n → ∀ i, f.pay i ≤ f.G₇ i

/-- Propositions 4.4–4.6 specialized to actual markings, after Lemma 4.3. -/
structure Inequalities : Prop where
  five : f.n = 5 → (∑ i, f.pay i) ≤ -210 / 2^21
  four : f.n = 4 → 1 ≤ f.q → (∑ i, f.pay i) ≤ -(m/5) * f.q
  six : f.n = 6 → 1 ≤ f.q → (∑ i, f.pay i) ≤ -(m/5) * f.q

def angularTerm (i : Fin f.n) : ℝ :=
  if f.n = 4 then 0.43 * (π/2 - f.t i) else 0.8 * (f.t i - π/3)

def cost (i : Fin f.n) : ℝ :=
  if f.n = 5 then -f.pay i else
    (f.angularTerm i - f.pay i) - (if f.marked i then m/5 else 0)

theorem angular_sum (hn : f.n = 4 ∨ f.n = 6) : ∑ i, f.angularTerm i = 0 := by
  rcases hn with h | h
  · simp only [angularTerm, h, ↓reduceIte, ← mul_sum, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, f.total]
    push_cast
    ring
  · have h4 : f.n ≠ 4 := by omega
    simp only [angularTerm, h4, ↓reduceIte]
    rw [← mul_sum, f.center, h]
    push_cast
    ring

theorem target_five (hn : f.n = 5) (ht : Target f.cost) :
    (∑ i, f.pay i) ≤ -210 / 2^21 ∧ (-210 / 2^21 : ℝ) < -m := by
  simp only [Target, theta, cost, hn, ↓reduceIte, sum_neg_distrib, scale] at ht
  norm_num at ht
  exact ⟨by linarith, by norm_num [m]⟩

theorem target_balance (hn : f.n = 4 ∨ f.n = 6) (ht : Target f.cost) :
    (∑ i, f.pay i) < -(m/5) * f.q := by
  have h5 : f.n ≠ 5 := by omega
  have hq : ∑ i, (if f.marked i then m/5 else 0) = (f.q : ℝ) * (m/5) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp only [Target, theta, cost, h5, ↓reduceIte, sum_sub_distrib, hq, f.angular_sum hn,
    scale] at ht
  norm_num at ht
  linarith

/-- Logical bridge to a graph exhaustion on one applicable grid. -/
theorem target_of_exhaustion [NeZero f.n] (M : Marking f.n) (hm : Required M)
    (_marks : M.mark = f.marked)
    (C : Cells f.n) (x : Angles f.n) (r : Aux f.n → ℝ)
    (hc : ContainsFan C x r f.cost)
    (he : ∀ w : Walk f.n, w.InGraph (graphOf C M) → ¬Bad C.total w) : Target f.cost := by
  by_contra h
  obtain ⟨w,_,hw,hb⟩ := proposition73 M hm f.cost h C x r hc
  exact he w hw hb

def charge : ℝ :=
  if f.n = 5 then m else if f.n = 4 ∨ f.n = 6 then m*f.q/5 else 0

theorem charge_nonneg : 0 ≤ f.charge := by
  have := m_pos
  unfold charge
  split_ifs <;> positivity

/-- Lemma 4.7, including unmarked fans and degrees outside 4,5,6. -/
theorem lemma47 (hd : f.ByDegree) (hp : f.Inequalities) :
    (∑ i, f.pay i) ≤ -f.charge := by
  have hdeg := f.deg
  unfold charge
  split
  · next h => exact (hp.five h).trans (by norm_num [m])
  · next h5 =>
    split
    · next h46 =>
      by_cases hq : f.q = 0
      · rw [hq, Nat.cast_zero, mul_zero, zero_div, neg_zero]
        rcases h46 with h | h
        · exact (sum_le_sum fun i _ => hd.four h i (f.no_marks hq i)).trans (f.price4 h)
        · exact (sum_le_sum fun i _ => hd.six h i (f.no_marks hq i)).trans (f.price6 h.ge)
      · have h : (∑ i, f.pay i) ≤ -(m/5) * f.q :=
          h46.elim (fun h => hp.four h (by omega)) (fun h => hp.six h (by omega))
        exact h.trans_eq (by ring)
    · next h46 =>
      rw [neg_zero]
      rcases (show f.n = 3 ∨ 7 ≤ f.n by omega) with h | h
      · exact (sum_le_sum fun i _ => hd.three h i).trans_eq (f.price3 h)
      · exact (sum_le_sum fun i _ => hd.high h i).trans (f.price7 h)

#print axioms lemma47

end P6.Fan
