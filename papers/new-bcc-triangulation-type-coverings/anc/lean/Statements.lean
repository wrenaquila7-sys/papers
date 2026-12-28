import Density
import Projected

/-! End-user statements. No prescribed ordering of the vertices of an input
simplex is needed. Each simplex in the mesh may choose its own labelling. -/
noncomputable section
namespace BCC
open Real MeasureTheory Metric
open scoped Classical Congruent

/-- Permute the four vertices of a 3-simplex to select the two opposite edges. -/
theorem sharp (s : Tet) (σ : Equiv.Perm (Fin 4)) {O : E} {μ : ℝ} (hμ : 0 < μ)
    (h : s.closedInterior ⊆ closedBall O μ) :
    let p := s.points ∘ σ
    volume.real s.closedInterior ≤
      μ^3 * (16/(15*√5)) * (1 + (π - dihedral (p 0) (p 1) (p 2) (p 3) -
        dihedral (p 2) (p 3) (p 0) (p 1))/5) ∧
    (volume.real s.closedInterior =
      μ^3 * (16/(15*√5)) * (1 + (π - dihedral (p 0) (p 1) (p 2) (p 3) -
        dihedral (p 2) (p 3) (p 0) (p 1))/5) ↔ p ≅ D₀ μ) := by
  have hr := theoremD_measure (s.reindex σ.symm) (O := O) hμ (by simpa using h)
  rw [Affine.Simplex.closedInterior_reindex] at hr
  exact hr

/-- The equality configuration exists at every positive scale. -/
theorem attained (μ : ℝ) (hμ : 0 < μ) :
    (∀ i, dist (D₀ μ i) 0 = μ) ∧
    tetVol (D₀ μ 0) (D₀ μ 1) (D₀ μ 2) (D₀ μ 3) = μ^3 * d₀ ∧
    tetVol (D₀ μ 0) (D₀ μ 1) (D₀ μ 2) (D₀ μ 3) = bound μ (D₀ μ 0) (D₀ μ 1) (D₀ μ 2) (D₀ μ 3) := by
  have hd (i : Fin 4) : dist (D₀ μ i) 0 = μ := by
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) hμ.le]
    fin_cases i <;> norm_num [D₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs,
      sq_abs, div_pow, sq_sqrt] <;> ring
  have hfr := (frame_iff_pattern _ _ _ _ _).mpr (pattern_D₀ μ)
  have hv := frame_triple hμ hfr
  rw [← tetVol_eq] at hv
  refine ⟨hd,hv,(oppositeEdge _ _ _ _ 0 μ hμ (by rw [hv]; unfold d₀; positivity)
    (hd 0).le (hd 1).le (hd 2).le (hd 3).le).2.mpr ?_⟩
  exact (frame_iff_congruent _ _ _ _ _).mp hfr

namespace Mesh

/-- Each cell admits an ordering with valences 4 on 01 and 23, and 6 on
its remaining edges. Valences are cardinalities of actual incident sets. -/
def LocalType (M : Mesh) : Prop :=
  ∀ t ∈ M.cells, ∃ σ : Equiv.Perm (Fin 4),
    ∀ p ∈ vertices t, ∀ q ∈ vertices t, p ≠ q →
      (M.fan p q).card = if marked (t.reindex σ) p q then 4 else 6

private lemma relabel {M : Mesh} (hb : M.LocalType) {μ : ℝ} (hf : M.Fits μ) :
    ∃ N : Mesh, N.BccType ∧ N.Fits μ ∧ N.sites = M.sites := by
  have hm : ∀ t : Tet, ∃ σ : Equiv.Perm (Fin 4), t ∈ M.cells →
      ∀ p ∈ vertices t, ∀ q ∈ vertices t, p ≠ q →
        (M.fan p q).card = if marked (t.reindex σ) p q then 4 else 6 := by
    intro t
    by_cases ht : t ∈ M.cells
    · obtain ⟨σ,hσ⟩ := hb t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨Equiv.refl _, fun h => (ht h).elim⟩
  choose σ hσ using hm
  let f : Tet → Tet := fun t => t.reindex (σ t)
  have fv (t : Tet) : vertices (f t) = vertices t := by
    ext p
    rw [mem_vertices, mem_vertices]
    change p ∈ Set.range (f t).points ↔ p ∈ Set.range t.points
    rw [show Set.range (f t).points = _ from t.reindex_range_points (σ t)]
  have fc (t : Tet) : (f t).closedInterior = t.closedInterior := t.closedInterior_reindex _
  let N : Mesh := {
    cells := f '' M.cells
    unique := by
      rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩ h
      rw [fv,fv] at h
      exact congrArg f (M.unique t ht s hs h)
    face := by
      rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
      rw [fc,fc]
      simpa only [f, Affine.Simplex.reindex_range_points] using M.face t ht s hs
    covers := by
      intro x
      obtain ⟨t,ht,hx⟩ := M.covers x
      exact ⟨f t,⟨t,ht,rfl⟩,by rw [fc]; exact hx⟩
    finite := by
      intro x r
      apply ((M.finite x r).image f).subset
      rintro _ ⟨⟨t,ht,rfl⟩,h⟩
      rw [fc] at h
      exact ⟨t,⟨ht,h⟩,rfl⟩
  }
  have eq (p q : E) : N.fan p q = (M.fan p q).image f := by
    ext t
    rw [N.mem_fan,N.mem_star,Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨s,hs,rfl⟩,hp⟩,hq⟩
      rw [fv] at hp hq
      exact ⟨s,M.mem_fan.mpr ⟨M.mem_star.mpr ⟨hs,hp⟩,hq⟩,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      rw [M.mem_fan,M.mem_star] at hs
      rw [fv]
      exact ⟨⟨⟨s,hs.1.1,rfl⟩,hs.1.2⟩,hs.2⟩
  refine ⟨N,?_,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩ p hp q hq hne
    rw [fv] at hp hq
    rw [eq, Finset.card_image_of_injOn]
    · exact hσ t ht p hp q hq hne
    · intro u hu v hv he
      apply M.unique u (M.mem_star.mp (M.mem_fan.mp hu).1).1 v
        (M.mem_star.mp (M.mem_fan.mp hv).1).1
      rw [← fv u, ← fv v, he]
  · rintro _ ⟨t,ht,rfl⟩
    rw [fc]
    exact hf t ht
  · ext p
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,hp⟩
      rw [fv] at hp
      exact ⟨t,ht,hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨f t,⟨t,ht,rfl⟩,by rw [fv]; exact hp⟩

/-- The nonperiodic conclusions of Theorem 5, including the finite count. -/
theorem nonperiodic (M : Mesh) (hb : M.LocalType)
    (μ : ℝ) (hμ : 0 < μ) (hf : M.Fits μ) :
    (∀ x : E, ∀ r : ℝ, 2*μ ≤ r →
      (4*π/3)*(r-2*μ)^3 / (μ^3 * (32/(5*√5))) ≤ ((M.sites ∩ closedBall x r).ncard:ℝ)) ∧
    ENNReal.ofReal (1/(μ^3 * (32/(5*√5)))) ≤ siteDensity M.sites ∧
    (∀ x, ∃ p ∈ M.sites, dist x p ≤ μ) ∧
    ENNReal.ofReal (5*√5*π/24) ≤ ballDensity M.sites μ := by
  obtain ⟨N,hn,hnf,he⟩ := relabel hb hf
  rw [← he]
  exact ⟨N.theoremE_count hn μ hμ hnf,site_density hn hμ hnf,balls_cover hμ hnf,
    ball_density hn hμ hnf⟩

end Mesh
end BCC
