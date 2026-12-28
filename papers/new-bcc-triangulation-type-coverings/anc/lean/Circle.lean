import Sweep

/-! Explicit coordinates on the plane perpendicular to the edge vector u. -/
noncomputable section
namespace BCC
open Real InnerProductGeometry MeasureTheory Set
open scoped RealInnerProductSpace Classical

def dir (a b : E) (r : ℝ) : E := cos r • a + sin r • b

def planeCoords (u a b : E) : Prop :=
  ∀ X Y : E, ⟪X,u⟫ = 0 → ⟪Y,u⟫ = 0 →
    ⟪X,a⟫ * ⟪Y,a⟫ + ⟪X,b⟫ * ⟪Y,b⟫ = ⟪X,Y⟫

private lemma unit_norm {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem planeCoords_exists {u X : E} (hu : u ≠ 0) (hX : X ≠ 0) (hxu : ⟪X,u⟫ = 0) :
    ∃ a b, planeCoords u a b := by
  let a := ‖X‖⁻¹ • X
  let z := ‖u‖⁻¹ • u
  let b := cross z a
  have ha : ‖a‖ = 1 := unit_norm hX
  have hz : ‖z‖ = 1 := unit_norm hu
  have haz : ⟪a,z⟫ = 0 := by
    unfold a z
    rw [real_inner_smul_left, real_inner_smul_right, hxu, mul_zero, mul_zero]
  have hb : ‖b‖^2 = 1 := by
    unfold b
    rw [cross_norm_sq, ha, hz, real_inner_comm a, haz]
    norm_num
  have hab : ⟪b,a⟫ = 0 := cross_orth_right _ _
  have he : cross a b = z := by
    rw [cross_swap b a]
    unfold b
    rw [triple_cross, real_inner_comm a, haz, real_inner_self_eq_norm_sq, ha]
    simp
  have ht (x : E) : cross z x = ⟪x,a⟫ • b - ⟪x,b⟫ • a := by
    conv_lhs => rw [← he]
    rw [triple_cross, real_inner_comm x a, real_inner_comm x b]
  refine ⟨a,b,?_⟩
  intro x y hx hy
  have hx' : ⟪x,z⟫ = 0 := by unfold z; rw [real_inner_smul_right, hx, mul_zero]
  have hy' : ⟪y,z⟫ = 0 := by unfold z; rw [real_inner_smul_right, hy, mul_zero]
  have h := cross_inner z x y
  rw [ht, ht, hz, hx', hy'] at h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a, hab] at h
  linarith

private lemma phase_aux {x y A : ℝ} (ha : A ≠ 0) (hs : x^2 + y^2 = A^2)
    (hx : x/A ≤ 0) :
    ∃ r ∈ Icc (0:ℝ) π, x = -(A * sin r) ∧ y = A * cos r := by
  have he : (x/A)^2 + (y/A)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hs, div_self (pow_ne_zero _ ha)]
  have hu : y/A ≤ 1 := by nlinarith [sq_nonneg (x/A)]
  have hl : -1 ≤ y/A := by nlinarith [sq_nonneg (x/A)]
  let r := arccos (y/A)
  have hc : cos r = y/A := cos_arccos hl hu
  have hr : r ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have h : sin r = -(x/A) := by
    apply (sq_eq_sq₀ (sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2) (neg_nonneg.mpr hx)).mp
    have hh := sin_sq_add_cos_sq r
    rw [hc] at hh
    nlinarith
  refine ⟨r,hr,?_,?_⟩
  · rw [h, mul_neg, neg_neg, mul_div_cancel₀ _ ha]
  · rw [hc, mul_div_cancel₀ _ ha]

private lemma phase {u a b X : E} (h : planeCoords u a b) (hx : X ≠ 0) (hu : ⟪X,u⟫ = 0) :
    ∃ A : ℝ, ∃ r ∈ Icc (0:ℝ) π, A ≠ 0 ∧ |A| = ‖X‖ ∧
      ⟪X,a⟫ = -(A * sin r) ∧ ⟪X,b⟫ = A * cos r := by
  have e := h X X hu hu
  rw [real_inner_self_eq_norm_sq, ← sq, ← sq] at e
  have hp := norm_pos_iff.mpr hx
  by_cases ha : ⟪X,a⟫ ≤ 0
  · obtain ⟨r,hr,he⟩ := phase_aux hp.ne' e (div_nonpos_of_nonpos_of_nonneg ha hp.le)
    exact ⟨‖X‖,r,hr,hp.ne',abs_of_pos hp,he⟩
  · have hh : ⟪X,a⟫^2 + ⟪X,b⟫^2 = (-‖X‖)^2 := by rw [neg_sq, e]
    obtain ⟨r,hr,he⟩ := phase_aux (neg_ne_zero.mpr hp.ne') hh
      (div_nonpos_of_nonneg_of_nonpos (le_of_not_ge ha) (neg_nonpos.mpr hp.le))
    exact ⟨-‖X‖,r,hr,neg_ne_zero.mpr hp.ne',by rw [abs_neg,abs_of_pos hp],he⟩

private theorem phase_read {a b X : E} {A x : ℝ}
    (ha : ⟪X,a⟫ = -(A * sin x)) (hb : ⟪X,b⟫ = A * cos x) (t : ℝ) :
    ⟪X,dir a b t⟫ = A * sin (t-x) := by
  rw [dir, inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, hb, sin_sub]
  ring

theorem plane_sweep {u a b X Y : E} (h : planeCoords u a b)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hu : ⟪X,u⟫ = 0) (hv : ⟪Y,u⟫ = 0)
    (f : ℝ → ℝ) (hf : ∀ t, ⟪X,dir a b t⟫ ≠ 0 → ⟪Y,dir a b t⟫ ≠ 0 →
      f t = if ⟪X,dir a b t⟫ * ⟪Y,dir a b t⟫ < 0 then 1 else 0) :
    (IntegrableOn f turn ∧ (∫ t in turn, f t) = angle X Y) ∧
    ∀ᵐ t ∂volume.restrict turn, ⟪X,dir a b t⟫ ≠ 0 ∧ ⟪Y,dir a b t⟫ ≠ 0 := by
  obtain ⟨A,x,hx',hA,hAx,h₁,h₂⟩ := phase h hx hu
  obtain ⟨B,y,hy',hB,hBy,h₃,h₄⟩ := phase h hy hv
  have hgood : ∀ᵐ t ∂volume.restrict turn, ⟪X,dir a b t⟫ ≠ 0 ∧ ⟪Y,dir a b t⟫ ≠ 0 := by
    simp_rw [phase_read h₁ h₂, phase_read h₃ h₄]
    exact (ae_wave hx' hA).and (ae_wave hy' hB)
  have dot : ⟪X,Y⟫ = A*B * cos (y-x) := by
    rw [← h X Y hu hv, h₁, h₂, h₃, h₄, cos_sub]
    ring
  refine ⟨?_,hgood⟩
  rw [angle, dot, ← hAx, ← hBy]
  apply wave_sweep hx' hy' hA hB
  filter_upwards [hgood] with t ht
  rw [hf t ht.1 ht.2, phase_read h₁ h₂, phase_read h₃ h₄, mul_mul_mul_comm A]

end BCC
