import Mean

/-! Simultaneous independent rounding of heights and the common half-axis
to endpoints in normalized coordinates. -/
noncomputable section
open Finset
namespace P6

def endpoint (b : Bool) : ℝ := if b then 1 else -1

def weight (r : ℝ) (b : Bool) := (1 + r * endpoint b)/2

theorem weight_one (r : ℝ) : ∑ b, weight r b = 1 := by
  simp [weight, endpoint]
  ring

theorem weight_mean (r : ℝ) : ∑ b, weight r b * endpoint b = r := by
  simp [weight, endpoint]
  ring

def InBox {ι : Type} (r : ι → ℝ) := ∀ i, -1 ≤ r i ∧ r i ≤ 1

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} (hr : InBox r)

def ends (hr : InBox r) : Law (ι → Bool) where
  w u := ∏ i, weight (r i) (u i)
  nonneg u := by
    refine prod_nonneg fun i _ => ?_
    have := hr i
    cases u i <;> simp [weight, endpoint] <;> linarith
  total := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i => weight (r i))]
    simp only [weight_one, prod_const_one]

theorem ends_factor (f : ι → Bool → ℝ) :
    (ends hr).mean (fun u => ∏ i, f i (u i)) =
    ∏ i, ∑ b, weight (r i) b * f i b := by
  rw [Fintype.prod_sum (κ := fun _ => Bool) (fun i b => weight (r i) b * f i b)]
  simp only [Law.mean, ends, prod_mul_distrib]

def observe (i j : ι) (b : Bool) := if i = j then endpoint b else 1

theorem ends_mean (i : ι) : (ends hr).mean (fun u => endpoint (u i)) = r i := by
  have h : ∀ j, (∑ b, weight (r j) b * observe i j b) = if i = j then r j else 1 := by
    intro j
    by_cases e : i = j <;> simp only [observe, ↓reduceIte, mul_one, e, weight_one, weight_mean]
  have e := ends_factor hr (observe i)
  simp_rw [h, Fintype.prod_ite_eq] at e
  simpa [observe, Fintype.prod_ite_eq] using e

theorem ends_mixed {i j : ι} (hne : i ≠ j) :
    (ends hr).mean (fun u => endpoint (u i) * endpoint (u j)) = r i * r j := by
  have h : ∀ l, (∑ b, weight (r l) b * (observe i l b * observe j l b)) =
      (if i = l then r l else 1) * (if j = l then r l else 1) := by
    intro l
    by_cases hi : i = l
    · subst l
      simp only [observe, ↓reduceIte, mul_one, hne.symm, weight_mean]
    · by_cases hj : j = l <;> simp only [observe, ↓reduceIte, mul_one, one_mul, hi, hj, weight_one, weight_mean]
  have e := ends_factor hr (fun l b => observe i l b * observe j l b)
  simp_rw [h, prod_mul_distrib, Fintype.prod_ite_eq] at e
  simpa [observe, Fintype.prod_ite_eq] using e

end P6
