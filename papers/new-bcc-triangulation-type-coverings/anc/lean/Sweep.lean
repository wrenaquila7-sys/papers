import Mesh

/-! If a line turns through a half-circle, the time for which two fixed
normal components have opposite signs is exactly the angle between them. -/
noncomputable section
namespace BCC
open Real MeasureTheory Filter Set
open scoped Classical

abbrev turn := Ioo (0:ℝ) π

theorem turn_length (k : ℝ) : (∫ _ : ℝ in turn, k) = π*k := by
  rw [setIntegral_const, volume_real_Ioo, sub_zero, max_eq_left pi_pos.le, smul_eq_mul]

private lemma almost_ne (a : ℝ) : ∀ᵐ t ∂volume.restrict turn, t ≠ a := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

lemma sin_shift_ne {t x : ℝ} (ht : t ∈ turn) (hx : x ∈ Icc (0:ℝ) π)
    (h : t ≠ x) : sin (t-x) ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) (by linarith [ht.1,hx.2])).ne
  · exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [ht.2,hx.1])).ne'

lemma ae_wave {x A : ℝ} (hx : x ∈ Icc (0:ℝ) π) (hA : A ≠ 0) :
    ∀ᵐ t ∂volume.restrict turn, A * sin (t-x) ≠ 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, almost_ne x] with t ht hne
  exact mul_ne_zero hA (sin_shift_ne ht hx hne)

private lemma sin_pair {t x y : ℝ} (ht : t ∈ turn) (hx : x ∈ Icc (0:ℝ) π)
    (hy : y ∈ Icc (0:ℝ) π) (hxy : x ≤ y) (h₁ : t ≠ x) (h₂ : t ≠ y) :
    if t ∈ Ioo x y then sin (t-x) * sin (t-y) < 0 else 0 < sin (t-x) * sin (t-y) := by
  have hpos : ∀ z ∈ Icc (0:ℝ) π, z < t → 0 < sin (t-z) :=
    fun z hz h => sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [ht.2,hz.1])
  have hneg : ∀ z ∈ Icc (0:ℝ) π, t < z → sin (t-z) < 0 :=
    fun z hz h => sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) (by linarith [ht.1,hz.2])
  split
  · next h => exact mul_neg_of_pos_of_neg (hpos x hx h.1) (hneg y hy h.2)
  · next h =>
      rcases lt_or_gt_of_ne h₁ with h₁ | h₁
      · exact mul_pos_of_neg_of_neg (hneg x hx h₁) (hneg y hy (h₁.trans_le hxy))
      · exact mul_pos (hpos x hx h₁) (hpos y hy ((lt_or_gt_of_ne h₂).resolve_left
          fun h₂' => h ⟨h₁,h₂'⟩))

private theorem ordered_sweep {x y A B : ℝ} (hx : x ∈ Icc (0:ℝ) π) (hy : y ∈ Icc (0:ℝ) π)
    (hxy : x ≤ y) (hA : A ≠ 0) (hB : B ≠ 0)
    (f : ℝ → ℝ) (hf : ∀ᵐ t ∂volume.restrict turn,
      f t = if A*B * (sin (t-x)*sin (t-y)) < 0 then 1 else 0) :
    IntegrableOn f turn ∧ (∫ t in turn, f t) = arccos (A*B * cos (y-x) / (|A| * |B|)) := by
  let g := (Ioo x y).indicator (fun _ => (1:ℝ))
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) turn := integrableOn_const measure_Ioo_lt_top.ne
  have hg : IntegrableOn g turn := h₁.indicator measurableSet_Ioo
  have hlen : (∫ t in turn, g t) = y-x := by
    have hsub : Ioo x y ⊆ turn := Ioo_subset_Ioo hx.1 hy.2
    unfold g
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      setIntegral_const, volume_real_Ioo, max_eq_left (sub_nonneg.mpr hxy), smul_eq_mul, mul_one]
  have hc := arccos_cos (sub_nonneg.mpr hxy) (by linarith [hy.2,hx.1])
  have hp := mul_ne_zero hA hB
  rw [← abs_mul]
  rcases lt_or_gt_of_ne hp with h | h
  · have he : f =ᵐ[volume.restrict turn] fun t => 1 - g t := by
      filter_upwards [hf, ae_restrict_mem measurableSet_Ioo, almost_ne x, almost_ne y]
        with t ht ht' hn hm
      have hs := sin_pair ht' hx hy hxy hn hm
      rw [ht]
      by_cases hmem : t ∈ Ioo x y
      · rw [ite_eq_left hmem] at hs
        rw [ite_eq_right (mul_pos_of_neg_of_neg h hs).not_gt, show g t = 1 from
          indicator_of_mem hmem _, sub_self]
      · rw [ite_eq_right hmem] at hs
        rw [ite_eq_left (mul_neg_of_neg_of_pos h hs), show g t = 0 from
          indicator_of_notMem hmem _, sub_zero]
    refine ⟨(integrableOn_congr_fun_ae he).mpr (h₁.sub hg), ?_⟩
    rw [integral_congr_ae he, integral_sub h₁ hg, turn_length, hlen, abs_of_neg h,
      div_neg, mul_div_cancel_left₀ _ hp, arccos_neg, hc, mul_one]
  · have he : f =ᵐ[volume.restrict turn] g := by
      filter_upwards [hf, ae_restrict_mem measurableSet_Ioo, almost_ne x, almost_ne y]
        with t ht ht' hn hm
      have hs := sin_pair ht' hx hy hxy hn hm
      rw [ht]
      by_cases hmem : t ∈ Ioo x y
      · rw [ite_eq_left hmem] at hs
        rw [ite_eq_left (mul_neg_of_pos_of_neg h hs)]
        exact (indicator_of_mem hmem (fun _ => (1:ℝ))).symm
      · rw [ite_eq_right hmem] at hs
        rw [ite_eq_right (mul_pos h hs).not_gt]
        exact (indicator_of_notMem hmem (fun _ => (1:ℝ))).symm
    refine ⟨(integrableOn_congr_fun_ae he).mpr hg, ?_⟩
    rw [integral_congr_ae he, hlen, abs_of_pos h, mul_div_cancel_left₀ _ hp, hc]

theorem wave_sweep {x y A B : ℝ} (hx : x ∈ Icc (0:ℝ) π) (hy : y ∈ Icc (0:ℝ) π)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (f : ℝ → ℝ) (hf : ∀ᵐ t ∂volume.restrict turn,
      f t = if A*B * (sin (t-x)*sin (t-y)) < 0 then 1 else 0) :
    IntegrableOn f turn ∧ (∫ t in turn, f t) = arccos (A*B * cos (y-x) / (|A| * |B|)) := by
  rcases le_total x y with h | h
  · exact ordered_sweep hx hy h hA hB f hf
  · rw [mul_comm A B, mul_comm |A| |B|, ← cos_neg, neg_sub]
    apply ordered_sweep hy hx h hB hA f
    filter_upwards [hf] with t ht
    rw [ht, mul_comm B A, mul_comm (sin (t-y))]

end BCC
