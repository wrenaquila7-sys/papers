import Constants

/-! Section 2, the reference-price sums. The weights are values at
one fixed T. Only their indicated signs enter the argument. -/
noncomputable section
open Real Finset
namespace P6

structure Fan where
  n : ℕ
  deg : 3 ≤ n
  t : Fin n → ℝ
  total : ∑ i, t i = 2*π
  pay : Fin n → ℝ
  marked : Fin n → Bool
  g₃ : ℝ
  g₄ : ℝ
  g₄' : ℝ
  g₄'' : ℝ
  g₆ : ℝ
  h₇ : ℝ
  h₄' : 0 ≤ g₄'
  h₄'' : 0 ≤ g₄''
  h₆ : 0 ≤ g₆
  h₇pos : 0 ≤ h₇

def clip (c t : ℝ) := max (-3*c) (min c (t-π/2))

namespace Fan

variable (f : Fan)

def q : ℕ := (univ.filter (fun i => f.marked i = true)).card

def G₃ (i : Fin f.n) := f.g₃ * (f.t i - 2*π/3)
def G₄ (i : Fin f.n) := f.g₄ * (f.t i - π/2) + f.g₄' * clip 0.012 (f.t i) +
  f.g₄'' * clip 0.045 (f.t i)
def G₆ (i : Fin f.n) := f.g₆ * (f.t i - π/3)
def G₇ (i : Fin f.n) := f.h₇ * (f.t i - 2*π/7)

theorem no_marks (h : f.q = 0) (i : Fin f.n) : f.marked i = false := by
  by_contra! hn
  have he : i ∈ univ.filter (fun j => f.marked j = true) := mem_filter.mpr
    ⟨mem_univ _, by simpa using hn⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨i,he⟩)) h

theorem center (a : ℝ) : ∑ i, (f.t i - a) = 2*π - f.n*a := by
  simp [sum_sub_distrib, f.total]

theorem clip_sum (hn : f.n = 4) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i, clip c (f.t i) ≤ 0 := by
  by_cases h : ∃ i, clip c (f.t i) = -3*c
  · obtain ⟨i,hi⟩ := h
    have ht : ∑ j ∈ univ.erase i, clip c (f.t j) ≤ ∑ _j ∈ univ.erase i, c :=
      sum_le_sum fun j _ => max_le (by linarith) (min_le_left _ _)
    have hcard : (univ.erase i).card = 3 := by simp [card_erase_of_mem, hn]
    rw [sum_const, hcard, nsmul_eq_mul] at ht
    rw [← sum_erase_add _ _ (mem_univ i), hi]
    push_cast at ht
    linarith
  · push Not at h
    apply le_trans (b := ∑ i, (f.t i - π/2))
    · refine sum_le_sum fun i _ => ?_
      have hi := h i
      unfold clip at hi ⊢
      rcases le_total (min c (f.t i - π/2)) (-3*c) with ha | ha
      · exact (hi (max_eq_left ha)).elim
      · rw [max_eq_right ha]
        exact min_le_right _ _
    · rw [f.center, hn]; norm_num; linarith

theorem price3 (hn : f.n = 3) : ∑ i, f.G₃ i = 0 := by
  unfold G₃
  rw [← mul_sum, f.center, hn]
  push_cast
  ring

theorem price4 (hn : f.n = 4) : ∑ i, f.G₄ i ≤ 0 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos f.h₄' (f.clip_sum hn (c := 0.012) (by norm_num))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos f.h₄'' (f.clip_sum hn (c := 0.045) (by norm_num))
  have hc : ∑ i, (f.t i - π/2) = 0 := by rw [f.center, hn]; push_cast; ring
  simp only [G₄, sum_add_distrib, ← mul_sum, hc, mul_zero, zero_add]
  exact add_nonpos h₁ h₂

theorem price6 (hn : 6 ≤ f.n) : ∑ i, f.G₆ i ≤ 0 := by
  unfold G₆
  rw [← mul_sum, f.center]
  apply mul_nonpos_of_nonneg_of_nonpos f.h₆
  have h : (6 : ℝ) ≤ f.n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

theorem price6_eq (hn : f.n = 6) : ∑ i, f.G₆ i = 0 := by
  unfold G₆
  rw [← mul_sum, f.center, hn]
  push_cast
  ring

theorem price7 (hn : 7 ≤ f.n) : ∑ i, f.G₇ i ≤ 0 := by
  unfold G₇
  rw [← mul_sum, f.center]
  apply mul_nonpos_of_nonneg_of_nonpos f.h₇pos
  have h : (7 : ℝ) ≤ f.n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

end Fan
end P6
