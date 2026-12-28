import Basic

/-! A single comparison with a doubled angle handles both the angle seen
from an edge and midpoint concavity in the paper. -/

noncomputable section
namespace BCC
open Real

theorem sin_atan_eq (x : ℝ) : sin (arctan x) = x * cos (arctan x) := by
  have h := tan_arctan x
  rw [tan_eq_sin_div_cos] at h
  exact (div_eq_iff (cos_arctan_pos x).ne').mp h

theorem le_double_atan {α r : ℝ} (hα : α ≤ π) (hr : 0 < r)
    (h : (1 - r^2) * sin α ≤ 2 * r * cos α) : α ≤ 2 * arctan r := by
  by_contra! hgt
  have hneg := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hgt)
    (by linarith [arctan_pos.mpr hr])
  rw [sin_sub, sin_two_mul, cos_two_mul', sin_atan_eq] at hneg
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (cos (arctan r)))
  linarith only [this, hneg]

theorem atan_mid {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    arctan x + arctan y ≤ 2 * arctan ((x+y)/2) := by
  apply le_double_atan (by linarith [arctan_lt_pi_div_two x, arctan_lt_pi_div_two y])
    (by positivity)
  rw [sin_add, cos_add, sin_atan_eq, sin_atan_eq]
  have h := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤
    (x+y) * cos (arctan x) * cos (arctan y) from
      (mul_pos (mul_pos (add_pos hx hy) (cos_arctan_pos x)) (cos_arctan_pos y)).le)
  linarith only [h]

end BCC
