import Frame

/-! Ball estimate and equality. We retain the unused square of the sum of
the four radius vectors until the last step of the estimate. -/
noncomputable section
namespace BCC
open Real
open scoped RealInnerProductSpace

theorem ball_estimate {A B C D O : E} {μ : ℝ}
    (ha : dist A O ≤ μ) (hb : dist B O ≤ μ) (hc : dist C O ≤ μ) (hd : dist D O ≤ μ) :
    2*‖B-A‖^2 + 2*‖D-C‖^2 + ‖C+D-(A+B)‖^2 ≤ 16*μ^2 := by
  have iden : 2*‖B-A‖^2 + 2*‖D-C‖^2 + ‖C+D-(A+B)‖^2 + ‖A+B+C+D-(4:ℝ) • O‖^2 =
      4 * (dist A O ^ 2 + dist B O ^ 2 + dist C O ^ 2 + dist D O ^ 2) := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_comm]
    ring
  have sqle : ∀ {X : E}, dist X O ≤ μ → dist X O ^ 2 ≤ μ^2 :=
    fun {_} h => pow_le_pow_left₀ dist_nonneg h _
  linarith only [iden, sqle ha, sqle hb, sqle hc, sqle hd, sq_nonneg ‖A+B+C+D-(4:ℝ) • O‖]

lemma orth_of_full_cross {u v : E} (hn : ‖cross u v‖ = ‖u‖ * ‖v‖) : ⟪u,v⟫ = 0 := by
  have h := cross_norm_sq u v
  rw [hn] at h
  nlinarith [sq_nonneg ⟪u,v⟫]

private lemma perp_of_full_triple {u v w : E} (hu : 0 < ‖u‖)
    (huv : ⟪u,v⟫ = 0) (ht : |⟪cross u v,w⟫| = ‖cross u v‖ * ‖w‖) : ⟪v,w⟫ = 0 := by
  have he : cross (cross u v) w = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, cross_norm_sq, ← sq_abs ⟪cross u v,w⟫, ht, mul_pow,
      sub_self]
  have hk := congrArg (fun x : E => ⟪x,u⟫) he
  rw [triple_cross] at hk
  simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm u v, huv, mul_zero, zero_sub, inner_zero_left, neg_eq_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_right (by positivity)

lemma frame_of_eq {u v w : E} {H μ : ℝ}
    (hb : 2*‖u‖^2 + 2*‖v‖^2 + ‖w‖^2 ≤ 16*μ^2)
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hle : H ≤ ‖w‖)
    (ht : |⟪cross u v,w⟫| = ‖cross u v‖ * H)
    (ha : ‖u‖ = 4*μ/√5) (hd : ‖v‖ = 4*μ/√5)
    (hH : H = 4*μ/√5) (hn : ‖cross u v‖ = ‖u‖ * ‖v‖) : frame u v w μ := by
  have hsq : (4*μ/√5)^2 = 16*μ^2/5 := by
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  have h₁ : ‖u‖^2 = 16*μ^2/5 := by rw [ha, hsq]
  have h₂ : ‖v‖^2 = 16*μ^2/5 := by rw [hd, hsq]
  have h₃ : ‖w‖^2 = 16*μ^2/5 := by
    have hh : 0 ≤ H := by linarith
    have := pow_le_pow_left₀ hh hle 2
    rw [hH, hsq] at this
    linarith
  have he : H = ‖w‖ := by
    rw [← sq_eq_sq₀ (by linarith : 0 ≤ H) (norm_nonneg w), hH, hsq, h₃]
  have huv := orth_of_full_cross hn
  rw [he] at ht
  refine ⟨h₁,h₂,h₃,huv,?_,perp_of_full_triple hu huv ht⟩
  apply perp_of_full_triple hv (by rw [real_inner_comm, huv])
  rw [cross_swap u v, inner_neg_left, abs_neg, norm_neg, ht]

theorem frame_triple {u v w : E} {μ : ℝ} (hμ : 0 < μ) (hf : frame u v w μ) :
    |⟪cross u v,w⟫| / 12 = μ^3 * d₀ := by
  obtain ⟨ha,hb,hw,huv,huw,hvw⟩ := hf
  have he := cross_norm_sq (cross u v) w
  rw [triple_cross, huw, hvw, zero_smul, zero_smul, sub_zero, norm_zero, cross_norm_sq,
    huv, ha, hb, hw] at he
  apply (sq_eq_sq₀ (by positivity) (by unfold d₀; positivity)).mp
  rw [div_pow, sq_abs, d₀, mul_pow, div_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  linarith only [he]

end BCC
