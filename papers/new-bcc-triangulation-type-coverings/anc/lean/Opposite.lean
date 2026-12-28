import Ball
import Geometry
import Scalar

/-! Theorem 4 with scale, ball centre and labelled congruence. -/
noncomputable section
namespace BCC
open Real
open scoped RealInnerProductSpace Congruent

theorem vector_bound {u v w : E} {μ : ℝ} (hμ : 0 < μ)
    (ht : 0 < |⟪cross u v,w⟫| / 12)
    (hb : 2*‖u‖^2 + 2*‖v‖^2 + ‖w‖^2 ≤ 16*μ^2) :
    |⟪cross u v,w⟫| / 12 ≤ μ^3 * d₀ * (1 + (π - opening u v w - opening v u (-w))/5) ∧
    (|⟪cross u v,w⟫| / 12 = μ^3 * d₀ * (1 + (π - opening u v w - opening v u (-w))/5) ↔
      frame u v w μ) := by
  have h₀ : 0 < |⟪cross u v,w⟫| := by linarith
  have hle := abs_real_inner_le_norm (cross u v) w
  have hn : 0 < ‖cross u v‖ :=
    pos_of_mul_pos_left (h₀.trans_le hle) (norm_nonneg _)
  have hab := hn.trans_le (cross_le u v)
  have hu := pos_of_mul_pos_left hab (norm_nonneg _)
  have hv := pos_of_mul_pos_right hab (norm_nonneg _)
  let H := |⟪cross u v,w⟫| / ‖cross u v‖
  have hH : 0 < H := div_pos h₀ hn
  have hHw : H ≤ ‖w‖ := (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hle)
  have hr : (‖u‖+‖v‖)^2 + H^2 ≤ 16*μ^2 := by
    nlinarith [sq_nonneg (‖u‖-‖v‖), pow_le_pow_left₀ hH.le hHw 2]
  have he : |⟪cross u v,w⟫| = ‖cross u v‖ * H := (mul_div_cancel₀ _ hn.ne').symm
  have hα := opening_le hu hn hH he
  have hβ : opening v u (-w) ≤ 2 * arctan (‖u‖/H) := by
    apply opening_le hv (by rw [cross_swap u v, norm_neg]; exact hn) hH
    rw [cross_swap u v, inner_neg_left, inner_neg_right, neg_neg, norm_neg, he]
  obtain ⟨est, eq⟩ := scalar_bound hu hv hH hμ hr (cross_le u v) hα hβ
  rw [← he] at est eq
  refine ⟨est, fun h => ?_, fun hf => ?_⟩
  · obtain ⟨e₁,e₂,e₃,e₄⟩ := eq h
    exact frame_of_eq hb hu hv hHw he e₁ e₂ e₃ e₄
  · have hvol := frame_triple hμ hf
    obtain ⟨ha,hb',hw,huv,huw,hvw⟩ := hf
    have h₁ := opening_right huv huw
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hb'.trans hw.symm))
    have h₂ : opening v u (-w) = π/2 := by
      apply opening_right (by rw [real_inner_comm, huv]) (by rw [inner_neg_right, hvw, neg_zero])
      rw [norm_neg]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha.trans hw.symm)
    rw [hvol, h₁, h₂]
    ring

theorem oppositeEdge : OppositeEdge := by
  intro A B C D O μ hμ ht ha hb hc hd
  rw [tetVol_eq] at ht
  rw [tetVol_eq, bound, dihedral_eq, dihedral_eq, ← frame_iff_congruent,
    show A+B-(C+D) = -(C+D-(A+B)) by module]
  exact vector_bound hμ ht (ball_estimate ha hb hc hd)

/-- The unit case with constants displayed as in the paper. -/
theorem theoremD (A B C D O : E) (ht : 0 < tetVol A B C D)
    (ha : dist A O ≤ 1) (hb : dist B O ≤ 1) (hc : dist C O ≤ 1) (hd : dist D O ≤ 1) :
    tetVol A B C D ≤ 16/(15*√5) * (1 + (π - dihedral A B C D - dihedral C D A B)/5) ∧
    (tetVol A B C D = 16/(15*√5) * (1 + (π - dihedral A B C D - dihedral C D A B)/5)
      ↔ ![A,B,C,D] ≅ D₀ 1) := by
  simpa only [bound, d₀, one_pow, one_mul] using
    oppositeEdge A B C D O 1 zero_lt_one ht ha hb hc hd

end BCC
