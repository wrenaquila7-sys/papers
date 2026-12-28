import Basic

/-! Cross products in L2 coordinates. -/
noncomputable section
namespace BCC
open Real InnerProductGeometry
open scoped RealInnerProductSpace Matrix

theorem cross_add (u v w : E) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, WithLp.ofLp_add, map_add, WithLp.toLp_add]

theorem cross_sub (u v w : E) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, WithLp.ofLp_sub, map_sub, WithLp.toLp_sub]

theorem cross_smul (u v : E) (t : ℝ) : cross u (t • v) = t • cross u v := by
  simp only [cross, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]

theorem cross_swap (u v : E) : cross v u = -cross u v := by
  simp only [cross, ← WithLp.toLp_neg, cross_anticomm]

theorem cross_diag (u : E) : cross u u = 0 := by
  simp [cross]

theorem cross_orth_left (u v : E) : ⟪cross u v, u⟫ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, cross]

theorem cross_orth_right (u v : E) : ⟪cross u v, v⟫ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, cross]

theorem cross_norm (u v : E) : ‖cross u v‖ = ‖u‖ * ‖v‖ * sin (angle u v) :=
  norm_ofLp_crossProduct u v

theorem cross_le (u v : E) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [cross_norm]
  exact mul_le_of_le_one_right (by positivity) (sin_le_one _)

theorem cross_norm_sq (u v : E) : ‖cross u v‖^2 = ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,
    cross, star_trivial, cross_dot_cross,
    dotProduct_comm u.ofLp v.ofLp, sq]

theorem triple_cross (u v w : E) :
    cross (cross u v) w = ⟪u,w⟫ • v - ⟪v,w⟫ • u := by
  simp only [cross, WithLp.ofLp_toLp, cross_cross_eq_smul_sub_smul,
    WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm w.ofLp u.ofLp, dotProduct_comm w.ofLp v.ofLp]

theorem double_cross_norm (u v w : E) :
    ‖cross (cross u w) (cross u v)‖ = |⟪cross u v,w⟫| * ‖u‖ := by
  rw [triple_cross, real_inner_comm (cross u v), cross_orth_left, zero_smul, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, real_inner_comm w]

theorem diff_sum_cross (X N : E) : cross (X-N) (X+N) = (2:ℝ) • cross X N := by
  rw [cross_add, cross_swap X (X-N), cross_swap N (X-N), cross_sub, cross_sub,
    cross_diag, cross_diag, cross_swap X N]
  module

theorem diff_sum_inner (X N : E) : ⟪X-N, X+N⟫ = ‖X‖^2 - ‖N‖^2 := by
  rw [inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm X N]
  ring

lemma cross_inner (u x y : E) :
    ⟪cross u x,cross u y⟫ = ‖u‖^2 * ⟪x,y⟫ - ⟪x,u⟫ * ⟪y,u⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, cross, star_trivial, cross_dot_cross,
    dotProduct_comm y.ofLp u.ofLp]

end BCC
