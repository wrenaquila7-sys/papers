import Incidence
import Mathlib.Analysis.Real.Pi.Bounds

/-! Count in a finite ball. Each marked edge pays half its weight to each
endpoint. This avoids choosing representatives of unoriented edges. -/
noncomputable section
namespace BCC
open Real MeasureTheory Metric Finset
open scoped Classical

def beta (a : ℝ) := 1/2 + (π/2 - a)/5

lemma beta_nonneg (t : Tet) (p : E) : 0 ≤ beta (cornerAngle t p) := by
  unfold beta cornerAngle dihedral
  split <;> linarith [Real.pi_lt_four, InnerProductGeometry.angle_le_pi
    (cross (t.points 1-t.points 0) (t.points 2-t.points 0))
    (cross (t.points 1-t.points 0) (t.points 3-t.points 0)),
    InnerProductGeometry.angle_le_pi
    (cross (t.points 3-t.points 2) (t.points 0-t.points 2))
    (cross (t.points 3-t.points 2) (t.points 1-t.points 2))]

lemma tet_payment {t : Tet} {O : E} {μ : ℝ} (hμ : 0 < μ)
    (h : t.closedInterior ⊆ closedBall O μ) :
    volume.real t.closedInterior ≤ (μ^3*d₀/2) * ∑ p ∈ vertices t, beta (cornerAngle t p) := by
  apply (theoremD_measure t hμ h).1.trans
  rw [vertices, sum_image t.independent.injective.injOn, Fin.sum_univ_four]
  unfold cornerAngle bound beta
  simp only [t.independent.injective.eq_iff]
  norm_num
  exact le_of_eq (by ring)

namespace Mesh
variable {M : Mesh}

lemma fan_payment {p q : E} (hq : q ∈ M.longs p)
    (ha : 2 * π ≤ ∑ t ∈ M.fan p q, cornerAngle t p) :
    ∑ t ∈ M.fan p q, beta (cornerAngle t p) ≤ 2 := by
  unfold beta
  rw [sum_add_distrib, sum_const, ← sum_div, sum_sub_distrib, sum_const, long_card hq]
  norm_num
  linarith

lemma star_payment (hb : M.BccType) {p : E} (hl : (M.longs p).card ≤ 6)
    (ha : ∀ q ∈ M.longs p, 2 * π ≤ ∑ t ∈ M.fan p q, cornerAngle t p) :
    ∑ t ∈ M.star p, beta (cornerAngle t p) ≤ 12 := by
  rw [through_long hb p (fun t => beta (cornerAngle t p))]
  calc
    _ ≤ ∑ _ ∈ M.longs p, (2:ℝ) := sum_le_sum fun q hq => fan_payment hq (ha q hq)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith [(show ((M.longs p).card:ℝ) ≤ 6 by exact_mod_cast hl)]

lemma patch_volume (M : Mesh) (x : E) {R : ℝ} (hR : 0 ≤ R) :
    (4*π/3)*R^3 ≤ ∑ t ∈ M.patch x R, volume.real t.closedInterior := by
  have hc : closedBall x R ⊆ ⋃ t ∈ M.patch x R, t.closedInterior := by
    intro y hy
    obtain ⟨t,ht,hyt⟩ := M.covers y
    exact Set.mem_iUnion₂.mpr ⟨t,M.mem_patch.mpr ⟨ht,y,hyt,hy⟩,hyt⟩
  have hk : IsCompact (⋃ t ∈ M.patch x R, t.closedInterior) :=
    (M.patch x R).finite_toSet.isCompact_biUnion fun t _ => t.isCompact_closedInterior
  calc
    _ = volume.real (closedBall x R) := by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    _ ≤ _ := (measureReal_mono hc hk.measure_lt_top.ne).trans
      (measureReal_biUnion_finset_le _ _)

lemma patch_vertices {μ r : ℝ} (hfit : M.Fits μ) (x : E)
    {t : Tet} (ht : t ∈ M.patch x (r - 2*μ)) {p : E} (hp : p ∈ vertices t) :
    p ∈ M.inBall x r := by
  obtain ⟨hc,y,hyt,hy⟩ := M.mem_patch.mp ht
  obtain ⟨O,hO⟩ := hfit t hc
  apply M.mem_inBall.mpr
  refine ⟨⟨t,hc,hp⟩,?_⟩
  have h₁ : dist p O ≤ μ := hO (vertex_mem hp)
  have h₂ : dist y O ≤ μ := hO hyt
  have h₃ : dist y x ≤ r - 2*μ := hy
  linarith [dist_triangle p y x, dist_triangle p O y, dist_comm O y]

lemma patch_payment {μ : ℝ} (hfit : M.Fits μ) {x : E} {r : ℝ}
    (hpay : ∀ p, ∑ t ∈ M.star p, beta (cornerAngle t p) ≤ 12) :
    ∑ t ∈ M.patch x (r-2*μ), ∑ p ∈ vertices t, beta (cornerAngle t p) ≤
      (M.inBall x r).card * (12:ℝ) := by
  let S := M.patch x (r-2*μ)
  have swap := interchange S (M.inBall x r) vertices (fun p => S ∩ M.star p)
    (fun t p => beta (cornerAngle t p)) (by
      intro t p
      rw [mem_inter, mem_star]
      exact ⟨fun h => ⟨patch_vertices hfit x h.1 h.2,h.1,(M.mem_patch.mp h.1).1,h.2⟩,
        fun h => ⟨h.2.1,h.2.2.2⟩⟩)
  rw [swap]
  calc
    _ ≤ ∑ p ∈ M.inBall x r, (12:ℝ) := by
      refine sum_le_sum fun p _ => le_trans ?_ (hpay p)
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun t _ _ => beta_nonneg t p)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Counting needs only the indicated one-sided star and angle estimates. -/
theorem count_of_local (hb : M.BccType) {μ : ℝ} (hμ : 0 < μ) (hfit : M.Fits μ)
    (hl : ∀ p, (M.longs p).card ≤ 6)
    (ha : ∀ p, ∀ q ∈ M.longs p, 2 * π ≤ ∑ t ∈ M.fan p q, cornerAngle t p)
    (x : E) (r : ℝ) (hr : 2*μ ≤ r) :
    (4*π/3)*(r-2*μ)^3 / (μ^3 * (32/(5*√5))) ≤
      ((M.sites ∩ closedBall x r).ncard : ℝ) := by
  have hsites : M.sites ∩ closedBall x r = ↑(M.inBall x r) := by
    ext p
    exact (M.mem_inBall).symm
  rw [hsites, Set.ncard_coe_finset, div_le_iff₀ (by positivity)]
  refine (M.patch_volume x (sub_nonneg.mpr hr)).trans ?_
  calc
    _ ≤ ∑ t ∈ M.patch x (r-2*μ), (μ^3*d₀/2) * ∑ p ∈ vertices t, beta (cornerAngle t p) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨O,hO⟩ := hfit t (M.mem_patch.mp ht).1
      exact tet_payment hμ hO
    _ ≤ (μ^3*d₀/2) * ((M.inBall x r).card * (12:ℝ)) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold d₀; positivity)
      exact patch_payment hfit (fun p => star_payment hb (hl p) (ha p))
    _ = _ := by unfold d₀; ring

end Mesh
end BCC
