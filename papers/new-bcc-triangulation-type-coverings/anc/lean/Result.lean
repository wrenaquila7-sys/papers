import Counting
import Sector
import Circle

/-! Close the marked-edge fans by integrating the two opposite incidences
of a rotating line. Then apply the finite count with no star assumptions. -/
noncomputable section
namespace BCC
open Real MeasureTheory Metric Set Filter
open scoped Classical

def visits (p q a b : E) (t : Tet) (r : ℝ) : ℝ :=
  hit t p q (dir a b r) + hit t p q (-dir a b r)

theorem visits_integral {t : Tet} {p q a b : E} (hm : marked t p q)
    (hc : planeCoords (q-p) a b) :
    (IntegrableOn (visits p q a b t) turn ∧
      (∫ r in turn, visits p q a b t r) = cornerAngle t p) ∧
    ∀ᵐ r ∂volume.restrict turn, transverse t p q (dir a b r) := by
  obtain ⟨X,Y,hx,hy,hu,hv,he,hd⟩ := sector_exists hm
  obtain ⟨hr,hgood⟩ := plane_sweep hc hx hy hu hv (visits p q a b t)
    (fun _ h₁ h₂ => (hd _ h₁ h₂).2)
  rw [he] at hr
  exact ⟨hr, hgood.mono (fun _ h => (hd _ h.1 h.2).1)⟩

namespace Mesh
variable {M : Mesh} {p q : E}

lemma marked_of_fan (hb : M.BccType) (hq : q ∈ M.longs p)
    {t : Tet} (ht : t ∈ M.fan p q) : marked t p q := by
  have hne := (M.mem_neighbors.mp (Finset.mem_filter.mp hq).1).1
  obtain ⟨hs,hv⟩ := M.mem_fan.mp ht
  exact (long_iff hb hs (Finset.mem_erase.mpr ⟨hne,hv⟩)).mp hq

/-- Sum of interior angles, with the line swept through a half-turn. -/
theorem angle_sum (hb : M.BccType) (hq : q ∈ M.longs p) :
    ∑ t ∈ M.fan p q, cornerAngle t p = 2 * π := by
  have hn := (Finset.mem_filter.mp hq).1
  have hne := (M.mem_neighbors.mp hn).1
  have hf := fan_nonempty hn
  obtain ⟨t,ht⟩ := fan_nonempty hn
  obtain ⟨X,Y,hx,_,hu,_⟩ := sector_exists (marked_of_fan hb hq ht)
  obtain ⟨a,b,hc⟩ := planeCoords_exists (sub_ne_zero.mpr hne) hx hu
  have h := fun t (ht : t ∈ M.fan p q) => visits_integral (marked_of_fan hb hq ht) hc
  have hg : ∀ᵐ r ∂volume.restrict turn, ∀ t ∈ M.fan p q, transverse t p q (dir a b r) :=
    (ae_ball_iff (M.fan p q).countable_toSet).mpr (fun t ht => (h t ht).2)
  have he : (fun r => ∑ t ∈ M.fan p q, visits p q a b t r)
      =ᵐ[volume.restrict turn] (fun _ => (2:ℝ)) := by
    filter_upwards [hg] with r hr
    have hn' : ∀ t ∈ M.fan p q, transverse t p q (-dir a b r) := by
      intro t ht i hip hiq
      rw [map_neg]
      exact neg_ne_zero.mpr (hr t ht i hip hiq)
    unfold visits
    rw [Finset.sum_add_distrib, transverse_hit hr hf, transverse_hit hn' hf]
    norm_num
  calc
    _ = ∑ t ∈ M.fan p q, ∫ r in turn, visits p q a b t r :=
      Finset.sum_congr rfl (fun t ht => (h t ht).1.2.symm)
    _ = ∫ r in turn, ∑ t ∈ M.fan p q, visits p q a b t r :=
      (integral_finsetSum (M.fan p q) (f := visits p q a b) (fun t ht => (h t ht).1.1)).symm
    _ = 2 * π := by rw [integral_congr_ae he, turn_length, mul_comm]

/-- The count in Theorem 5. -/
theorem theoremE_count (M : Mesh) (hb : M.BccType)
    (μ : ℝ) (hμ : 0 < μ) (hfit : M.Fits μ) (x : E) (r : ℝ) (hr : 2*μ ≤ r) :
    (4*π/3)*(r-2*μ)^3 / (μ^3 * (32/(5*√5))) ≤
      ((M.sites ∩ closedBall x r).ncard : ℝ) :=
  count_of_local hb hμ hfit (at_most_six hb) (fun _ _ hq => (angle_sum hb hq).ge) x r hr

end Mesh
end BCC
