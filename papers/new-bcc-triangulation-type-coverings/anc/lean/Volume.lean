import Opposite
import Mathlib.Geometry.Euclidean.Volume.Basic

/-! Relate the triple product to Mathlib's simplex and Lebesgue volumes.
The last vertex is the apex in both dimensions. -/
noncomputable section
namespace BCC
open Real Affine
open scoped RealInnerProductSpace Congruent

abbrev Tet := Simplex ℝ E 3

private lemma foot_induction {n : ℕ} [NeZero n] (s : Simplex ℝ E n)
    {i j : Fin (n+1)} (hji : j ≠ i) (P : E → Prop)
    (hp : ∀ k, k ≠ i → P (s.points k - s.points j))
    (hz : P 0) (hadd : ∀ x y, P x → P y → P (x+y))
    (hsmul : ∀ (a : ℝ) x, P x → P (a • x)) :
    P (s.altitudeFoot i - s.points j) := by
  have hj : s.points j ∈ s.points '' {i}ᶜ := ⟨j,hji,rfl⟩
  have h := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
    (s.altitudeFoot_mem_affineSpan_image_compl i) (mem_affineSpan ℝ hj)
  rw [vectorSpan_eq_span_vsub_set_right ℝ hj, vsub_eq_sub] at h
  refine Submodule.span_induction (p := fun x _ => P x) ?_ hz
    (fun x y _ _ => hadd x y) (fun a x _ => hsmul a x) h
  rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
  exact hp k hk

private lemma altitude_normal {n : ℕ} [NeZero n] (s : Simplex ℝ E n)
    {i j k : Fin (n+1)} (hij : i ≠ j) (hik : i ≠ k) :
    ⟪s.points j - s.points k,s.points i - s.altitudeFoot i⟫ = 0 := by
  have hj := s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
  have hk := s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik
  simp only [vsub_eq_sub, inner_sub_left] at hj hk ⊢
  linarith

private lemma triangle_vol (s : Simplex ℝ E 2) :
    s.volume = ‖cross (s.points 1 - s.points 0) (s.points 2 - s.points 0)‖ / 2 := by
  let u := s.points 1 - s.points 0
  let F := s.altitudeFoot 2
  have hz : cross u (F - s.points 0) = 0 := by
    refine foot_induction s (by decide : (0:Fin 3) ≠ 2) (fun x => cross u x = 0)
      ?_ (by simp [cross]) (by intros; rw [cross_add]; simp_all only [add_zero])
      (by intros; rw [cross_smul]; simp_all only [smul_zero])
    intro k hk
    fin_cases k
    · simp [cross]
    · exact cross_diag _
    · exact (hk rfl).elim
  have hc : cross u (s.points 2 - s.points 0) = cross u (s.points 2 - F) := by
    rw [show s.points 2 - s.points 0 = (s.points 2 - F) + (F - s.points 0) by module,
      cross_add, hz, add_zero]
  have ha : ⟪u,s.points 2 - F⟫ = 0 :=
    altitude_normal s (by decide : (2:Fin 3) ≠ 1) (by decide : (2:Fin 3) ≠ 0)
  rw [s.volume_eq 2, Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
    Simplex.faceOpposite_point_eq_point_succAbove]
  change (↑(2:ℕ):ℝ)⁻¹ * dist (s.points 2) F * dist (s.points 0) (s.points 1) =
    ‖cross u (s.points 2 - s.points 0)‖ / 2
  rw [hc, cross_norm, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp ha,
    sin_pi_div_two, dist_comm (s.points 0), dist_eq_norm, dist_eq_norm]
  unfold u
  norm_num
  ring

private lemma tet_height (s : Tet) :
    |⟪cross (s.points 1 - s.points 0) (s.points 2 - s.points 0),s.points 3 - s.points 0⟫| =
    ‖cross (s.points 1 - s.points 0) (s.points 2 - s.points 0)‖ * s.height 3 := by
  let u := s.points 1 - s.points 0
  let v := s.points 2 - s.points 0
  let F := s.altitudeFoot 3
  have hz : ⟪cross u v,F - s.points 0⟫ = 0 := by
    refine foot_induction s (by decide : (0:Fin 4) ≠ 3) (fun x => ⟪cross u v,x⟫ = 0)
      ?_ (by simp) ?_ ?_
    · intro k hk
      fin_cases k
      · simp
      · exact cross_orth_left _ _
      · exact cross_orth_right _ _
      · exact (hk rfl).elim
    · intro x y hx hy
      rw [inner_add_right, hx, hy, zero_add]
    · intro a x hx
      rw [real_inner_smul_right, hx, mul_zero]
  have h₁ : ⟪u,s.points 3 - F⟫ = 0 :=
    altitude_normal s (by decide : (3:Fin 4) ≠ 1) (by decide : (3:Fin 4) ≠ 0)
  have h₂ : ⟪v,s.points 3 - F⟫ = 0 :=
    altitude_normal s (by decide : (3:Fin 4) ≠ 2) (by decide : (3:Fin 4) ≠ 0)
  have he := cross_norm_sq (cross u v) (s.points 3 - F)
  rw [triple_cross, h₁, h₂, zero_smul, zero_smul, sub_zero, norm_zero] at he
  change |⟪cross u v,s.points 3 - s.points 0⟫| = ‖cross u v‖ * dist (s.points 3) F
  rw [show s.points 3 - s.points 0 = (s.points 3 - F) + (F - s.points 0) by module,
    inner_add_right, hz, add_zero, dist_eq_norm]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_abs, mul_pow]
  linarith

theorem tet_volume (s : Tet) :
    s.volume = tetVol (s.points 0) (s.points 1) (s.points 2) (s.points 3) := by
  rw [s.volume_eq 3, triangle_vol, Simplex.faceOpposite_point_eq_point_succAbove,
    Simplex.faceOpposite_point_eq_point_succAbove, Simplex.faceOpposite_point_eq_point_succAbove,
    tetVol, tet_height]
  change (↑(3:ℕ):ℝ)⁻¹ * s.height 3 *
    (‖cross (s.points 1 - s.points 0) (s.points 2 - s.points 0)‖ / 2) = _
  norm_num
  ring

theorem tet_measure (s : Tet) : MeasureTheory.volume.real s.closedInterior =
    tetVol (s.points 0) (s.points 1) (s.points 2) (s.points 3) := by
  rw [← s.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin, tet_volume]

/-- Theorem 4 in terms of an actual 3-simplex, with Lebesgue volume. -/
theorem theoremD_measure (s : Tet) {O : E} {μ : ℝ} (hμ : 0 < μ)
    (h : s.closedInterior ⊆ Metric.closedBall O μ) :
    MeasureTheory.volume.real s.closedInterior ≤
      bound μ (s.points 0) (s.points 1) (s.points 2) (s.points 3) ∧
    (MeasureTheory.volume.real s.closedInterior =
      bound μ (s.points 0) (s.points 1) (s.points 2) (s.points 3) ↔ s.points ≅ D₀ μ) := by
  have ht := s.volume_pos
  rw [tet_volume] at ht
  have hpt (i : Fin 4) : dist (s.points i) O ≤ μ := h (s.point_mem_closedInterior i)
  rw [tet_measure, show s.points = ![s.points 0,s.points 1,s.points 2,s.points 3] from
    by funext i; fin_cases i <;> rfl]
  exact oppositeEdge _ _ _ _ O μ hμ ht (hpt _) (hpt _) (hpt _) (hpt _)

end BCC
