import Statements
import Mathlib.Geometry.Euclidean.Projection

/-! Convert distance congruence to an actual affine isometry, using one
perpendicular-bisector reflection at each induction step. -/
noncomputable section
namespace BCC
open AffineSubspace EuclideanGeometry MeasureTheory Metric
open scoped Congruent

theorem moves_vertices {ι : Type} [Fintype ι] {p q : ι → E} :
    p ≅ q ↔ ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ i, f (p i) = q i := by
  classical
  constructor
  · intro h
    suffices ∀ s : Finset ι, ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ i ∈ s, f (p i) = q i by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨AffineIsometryEquiv.refl ℝ E, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨f,hf⟩ := ih
      refine ⟨f.trans (reflection (perpBisector (f (p i)) (q i))), ?_⟩
      intro j hj
      change reflection (perpBisector (f (p i)) (q i)) (f (p j)) = q j
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact reflection_perpBisector_left _ _
      · refine Eq.trans ((reflection_eq_self_iff _).mpr ?_) (hf j hj)
        rw [mem_perpBisector_iff_dist_eq, f.isometry.dist_eq, hf j hj,
          h.dist_eq]
  · rintro ⟨f,hf⟩
    apply Congruent.of_dist_eq
    intro i j
    rw [← hf i, ← hf j, f.isometry.dist_eq]

theorem rigid (s : Tet) (σ : Equiv.Perm (Fin 4)) {O : E} {μ : ℝ} (hμ : 0 < μ)
    (h : s.closedInterior ⊆ closedBall O μ) :
    let p := s.points ∘ σ
    volume.real s.closedInterior = bound μ (p 0) (p 1) (p 2) (p 3) ↔
      ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ i, f (p i) = D₀ μ i :=
  (sharp s σ hμ h).2.trans moves_vertices

end BCC
