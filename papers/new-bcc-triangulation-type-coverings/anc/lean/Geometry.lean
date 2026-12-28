import Angles
import Cross

/-! Steps 1-2. The vector w = C+D-(A+B) is twice the midpoint difference.
For the two angles we can use (u,v,w) and (v,u,-w). -/
noncomputable section
namespace BCC
open Real InnerProductGeometry
open scoped RealInnerProductSpace

def opening (u v w : E) : ℝ :=
  angle (cross u w - cross u v) (cross u w + cross u v)

theorem dihedral_eq (A B C D : E) :
    dihedral A B C D = opening (B-A) (D-C) (C+D-(A+B)) := by
  rw [dihedral, opening, ← cross_sub, ← cross_add,
    show C+D-(A+B)-(D-C) = (2:ℝ) • (C-A) - (B-A) by module,
    show C+D-(A+B)+(D-C) = (2:ℝ) • (D-A) - (B-A) by module,
    cross_sub _ ((2:ℝ) • (C-A)), cross_sub _ ((2:ℝ) • (D-A)), cross_smul, cross_smul, cross_diag, sub_zero, sub_zero,
    angle_smul_left_of_pos _ _ (by norm_num : (0:ℝ) < 2),
    angle_smul_right_of_pos _ _ (by norm_num : (0:ℝ) < 2)]

private theorem triple_mid (u v w : E) :
    ⟪cross u (w-v), v+w-u⟫ = -2 * ⟪cross u v, w⟫ := by
  have h := cross_orth_right u (v+w)
  rw [cross_sub, inner_sub_left]
  rw [cross_add] at h
  simp only [inner_sub_right, inner_add_left, inner_add_right, cross_orth_left,
    cross_orth_right] at h ⊢
  linarith

theorem tetVol_eq (A B C D : E) :
    tetVol A B C D = |⟪cross (B-A) (D-C), C+D-(A+B)⟫| / 12 := by
  have h := triple_mid (B-A) (C-A) (D-A)
  rw [show D-A-(C-A) = D-C by module, show C-A+(D-A)-(B-A) = C+D-(A+B) by module] at h
  rw [tetVol, h, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-- X+N and X-N are the two normals after doubling. p is the distance of the
origin from their line, so p is at most the norm of X. -/
private lemma seen {X N : E} {p : ℝ} (hp : 0 < p) (hn : 0 < ‖N‖)
    (ht : ‖cross X N‖ = ‖N‖ * p) :
    angle (X-N) (X+N) ≤ 2 * arctan (‖N‖ / p) := by
  have hl : p ≤ ‖X‖ := by
    apply le_of_mul_le_mul_left _ hn
    rw [← ht, mul_comm]
    exact cross_le X N
  have hs : sin (angle (X-N) (X+N)) * (‖X-N‖ * ‖X+N‖) = 2 * (‖N‖ * p) := by
    rw [mul_comm, ← cross_norm, diff_sum_cross, norm_smul, ht, Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)]
  have hz : 0 < ‖X-N‖ * ‖X+N‖ := by
    refine (show 0 ≤ ‖X-N‖ * ‖X+N‖ by positivity).lt_of_ne ?_
    intro he
    rw [← he, mul_zero] at hs
    exact (show 0 < 2 * (‖N‖ * p) by positivity).ne hs
  apply le_double_atan (angle_le_pi _ _) (div_pos hn hp)
  apply le_of_mul_le_mul_right _ hz
  rw [mul_assoc, mul_assoc (2 * _), hs, cos_angle_mul_norm_mul_norm, diff_sum_inner]
  have hp2 := (sq_le_sq₀ hp.le (norm_nonneg X)).mpr hl
  field_simp
  nlinarith

theorem opening_le {u v w : E} {H : ℝ} (hu : 0 < ‖u‖)
    (hn : 0 < ‖cross u v‖) (hH : 0 < H)
    (ht : |⟪cross u v,w⟫| = ‖cross u v‖ * H) :
    opening u v w ≤ 2 * arctan (‖v‖ / H) := by
  have h : ‖cross (cross u w) (cross u v)‖ = ‖cross u v‖ * (‖u‖ * H) := by
    rw [double_cross_norm, ht]
    ring
  refine (seen (mul_pos hu hH) hn h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [arctan_le_arctan_iff, div_le_div_iff₀ (mul_pos hu hH) hH, ← mul_assoc,
    mul_comm ‖v‖ ‖u‖]
  exact mul_le_mul_of_nonneg_right (cross_le u v) hH.le

theorem opening_right {u v w : E} (huv : ⟪u,v⟫ = 0)
    (huw : ⟪u,w⟫ = 0) (hvw : ‖v‖ = ‖w‖) : opening u v w = π/2 := by
  rw [opening, ← inner_eq_zero_iff_angle_eq_pi_div_two, diff_sum_inner,
    cross_norm_sq, cross_norm_sq, huv, huw, hvw, sub_self]

end BCC
