import Result

/-! The nonperiodic conclusions of Theorem 5. Use extended nonnegative
reals for the two lower densities, allowing unbounded multiplicity. -/
noncomputable section
namespace BCC
open Real Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal Classical

def siteDensity (P : Set E) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ⨅ x : E, ENNReal.ofReal
    (((P ∩ closedBall x r).ncard:ℝ) / ((4*π/3)*r^3))) atTop

def ballDensity (P : Set E) (μ : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ⨅ x : E,
    (∑' p : E, if p ∈ P then volume (closedBall p μ ∩ closedBall x r) else 0) /
      ENNReal.ofReal ((4*π/3)*r^3)) atTop

lemma hull_cover {t : Tet} {O x : E} {μ : ℝ} (hμ : 0 < μ)
    (h : t.closedInterior ⊆ closedBall O μ) (hx : x ∈ t.closedInterior) :
    ∃ i, dist x (t.points i) ≤ μ := by
  by_contra! hm
  have hn (i : Fin 4) : 0 < ⟪x - t.points i, x-O⟫ := by
    have hh : dist (t.points i) O ≤ μ := h (t.point_mem_closedInterior i)
    have hm' := hm i
    rw [dist_eq_norm] at hh hm'
    have ht := norm_sub_sq_real (x-t.points i) (x-O)
    rw [show x-t.points i-(x-O) = -(t.points i-O) by module, norm_neg] at ht
    nlinarith [norm_nonneg (t.points i-O), sq_nonneg ‖x-O‖]
  have e : ∑ i, coord t i x • (x - t.points i) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul,
      show ∑ i, coord t i x = 1 from (basis t).sum_coord_apply_eq_one _,
      show ∑ i, coord t i x • t.points i = x from (basis t).linear_combination_coord_eq_self _,
      one_smul, sub_self]
  obtain ⟨i,hi⟩ : ∃ i, 0 < coord t i x := by
    by_contra! hc
    have h₀ := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hc i)
    rw [show ∑ i, coord t i x = 1 from (basis t).sum_coord_apply_eq_one _] at h₀
    exact one_pos.not_ge h₀
  have hh := congrArg (fun y : E => ⟪y,x-O⟫) e
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hh
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (in_tet.mp hx j) (hn j).le)
    ⟨i,Finset.mem_univ i,mul_pos hi (hn i)⟩).ne hh.symm

private lemma boundary_limit (c d : ℝ) :
    Tendsto (fun r : ℝ => ENNReal.ofReal (c * (1 - d/r)^3)) atTop (𝓝 (ENNReal.ofReal c)) := by
  apply ENNReal.tendsto_ofReal
  have h : Tendsto (fun r : ℝ => d/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x := c)).mul
    (((tendsto_const_nhds (x := (1:ℝ))).sub h).pow 3)

namespace Mesh
variable {M : Mesh} {μ : ℝ}

theorem balls_cover (hμ : 0 < μ) (hfit : M.Fits μ) (x : E) :
    ∃ p ∈ M.sites, dist x p ≤ μ := by
  obtain ⟨t,ht,hx⟩ := M.covers x
  obtain ⟨O,hO⟩ := hfit t ht
  obtain ⟨i,hi⟩ := hull_cover hμ hO hx
  exact ⟨t.points i,⟨t,ht,vertex t i⟩,hi⟩

def UniformCount (M : Mesh) (V L : ℝ) : Prop :=
  ∀ x : E, ∀ r : ℝ, L ≤ r →
    (4*π/3)*(r-L)^3 / V ≤ ((M.sites ∩ closedBall x r).ncard:ℝ)

theorem UniformCount.sites {V L : ℝ} (h : M.UniformCount V L) (hV : 0 < V) (hL : 0 < L) :
    ENNReal.ofReal (1/V) ≤ siteDensity M.sites := by
  refine (boundary_limit _ L).liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop L] with r hr
  have hr' := hL.trans_le hr
  apply le_iInf
  intro x
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h x r hr)
  field_simp

theorem site_density (hb : M.BccType) (hμ : 0 < μ) (hfit : M.Fits μ) :
    ENNReal.ofReal (1/(μ^3 * (32/(5*√5)))) ≤ siteDensity M.sites :=
  UniformCount.sites (M.theoremE_count hb μ hμ hfit) (by positivity) (by positivity)

private lemma contained_mass (M : Mesh) (x : E) (r : ℝ) (hμ : 0 < μ) :
    ENNReal.ofReal (((M.sites ∩ closedBall x (r-μ)).ncard:ℝ) * ((4*π/3)*μ^3)) ≤
      ∑' p : E, if p ∈ M.sites then volume (closedBall p μ ∩ closedBall x r) else 0 := by
  have hsites : M.sites ∩ closedBall x (r-μ) = ↑(M.inBall x (r-μ)) := by
    ext p
    exact M.mem_inBall.symm
  apply le_trans _ (sum_le_tsum (M.inBall x (r-μ)))
  rw [hsites, Set.ncard_coe_finset, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun p hp => ?_)
  obtain ⟨hs,hd⟩ := M.mem_inBall.mp hp
  have hsub : closedBall p μ ⊆ closedBall x r := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y p x]
  rw [ite_eq_left hs, Set.inter_eq_self_of_subset_left hsub,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hμ.le, mul_comm π, mul_comm]

theorem UniformCount.balls {V L : ℝ} (hc : M.UniformCount V L) (hV : 0 < V) (hL : 0 < L)
    (hμ : 0 < μ) :
    ENNReal.ofReal ((4*π/3)*μ^3/V) ≤ ballDensity M.sites μ := by
  refine (boundary_limit _ (L+μ)).liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop (L+μ)] with r hr
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  apply le_iInf
  intro x
  refine le_trans ?_ (ENNReal.div_le_div_right (contained_mass M x r hμ) _)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  have h := hc x (r-μ) (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4*π/3)*μ^3))
  field_simp
  ring

theorem ball_density (hb : M.BccType) (hμ : 0 < μ) (hfit : M.Fits μ) :
    ENNReal.ofReal (5*√5*π/24) ≤ ballDensity M.sites μ := by
  have h : (5*√5*π/24) = (4*π/3)*μ^3/(μ^3 * (32/(5*√5))) := by field_simp; norm_num
  rw [h]
  exact UniformCount.balls (M.theoremE_count hb μ hμ hfit) (by positivity) (by positivity) hμ

end Mesh
end BCC
