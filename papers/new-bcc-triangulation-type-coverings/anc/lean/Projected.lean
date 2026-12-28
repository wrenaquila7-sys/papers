import Cross
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Check the dihedral convention against actual perpendicular projections. -/
noncomputable section
namespace BCC
open Real InnerProductGeometry Submodule
open scoped RealInnerProductSpace

private lemma right_cross_isometry {u x y : E} (hu : u ≠ 0)
    (hx : ⟪x,u⟫ = 0) (hy : ⟪y,u⟫ = 0) :
    angle (cross x u) (cross y u) = angle x y := by
  have hn (v : E) (hv : ⟪v,u⟫ = 0) : ‖cross u v‖ = ‖u‖ * ‖v‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [cross_norm_sq, real_inner_comm v u, hv, mul_pow, zero_pow (by decide : 2 ≠ 0),
      sub_zero]
  rw [cross_swap u x, cross_swap u y, angle_neg_neg, angle, angle, cross_inner, hx, hy,
    mul_zero, sub_zero, hn x hx, hn y hy, mul_mul_mul_comm ‖u‖ ‖x‖ ‖u‖ ‖y‖, ← sq,
    mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]

private lemma projection_identity {u : E} (hu : u ≠ 0) (x : E) :
    cross (cross u x) u = ‖u‖^2 • ((ℝ ∙ u)ᗮ.starProjection x) := by
  rw [triple_cross, real_inner_self_eq_norm_sq, real_inner_comm u x,
    starProjection_orthogonal_val, starProjection_singleton ℝ, smul_sub, smul_smul]
  rw [RCLike.ofReal_real_eq_id, id_eq]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]

theorem dihedral_projection {A B : E} (C D : E) (h : B ≠ A) :
    dihedral A B C D =
      angle ((ℝ ∙ (B-A))ᗮ.starProjection (C-A)) ((ℝ ∙ (B-A))ᗮ.starProjection (D-A)) := by
  have hu := sub_ne_zero.mpr h
  rw [dihedral, ← right_cross_isometry hu (cross_orth_left _ _) (cross_orth_left _ _),
    projection_identity hu, projection_identity hu,
    angle_smul_smul (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]

end BCC
