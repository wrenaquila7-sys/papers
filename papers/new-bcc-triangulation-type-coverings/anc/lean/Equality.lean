import Rigid

/-! Theorem 4 with the case of equality in the words of the paper. Equality holds if and only if
an isometry of the space maps the tetrahedron onto mu D0 and takes the two chosen opposite edges
to the two long edges of mu D0, in either order. -/
noncomputable section
namespace BCC
open Real MeasureTheory Metric
open scoped Congruent

private lemma pair_sq {a b X Y : E} {k : ℝ} (hab : dist a b ^ 2 = k)
    (hX : X ∈ ({a, b} : Set E)) (hY : Y ∈ ({a, b} : Set E)) (hne : X ≠ Y) :
    dist X Y ^ 2 = k := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl
  all_goals rcases hY with rfl | rfl
  · exact absurd rfl hne
  · exact hab
  · rw [dist_comm]
    exact hab
  · exact absurd rfl hne

private lemma cross_sq {a b c d X Y : E} {k : ℝ} (hac : dist a c ^ 2 = k)
    (had : dist a d ^ 2 = k) (hbc : dist b c ^ 2 = k) (hbd : dist b d ^ 2 = k)
    (hX : X ∈ ({a, b} : Set E)) (hY : Y ∈ ({c, d} : Set E)) :
    dist X Y ^ 2 = k := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl
  all_goals rcases hY with rfl | rfl
  all_goals assumption

/-- If an isometry takes the edges AB and CD to the two long edges of mu D0, in either order,
then the six distances of ABCD are those of mu D0. -/
private lemma pattern_of_images {A B C D : E} {μ : ℝ} (f : E ≃ᵃⁱ[ℝ] E)
    (hAB : A ≠ B) (hCD : C ≠ D)
    (h : (f '' {A, B} = {D₀ μ 0, D₀ μ 1} ∧ f '' {C, D} = {D₀ μ 2, D₀ μ 3}) ∨
      (f '' {A, B} = {D₀ μ 2, D₀ μ 3} ∧ f '' {C, D} = {D₀ μ 0, D₀ μ 1})) :
    pattern A B C D μ := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := pattern_D₀ μ
  have mA : f A ∈ f '' {A, B} := Set.mem_image_of_mem f (by simp)
  have mB : f B ∈ f '' {A, B} := Set.mem_image_of_mem f (by simp)
  have mC : f C ∈ f '' {C, D} := Set.mem_image_of_mem f (by simp)
  have mD : f D ∈ f '' {C, D} := Set.mem_image_of_mem f (by simp)
  have nAB : f A ≠ f B := f.injective.ne hAB
  have nCD : f C ≠ f D := f.injective.ne hCD
  unfold pattern
  rw [← f.dist_map A B, ← f.dist_map C D, ← f.dist_map A C, ← f.dist_map A D,
    ← f.dist_map B C, ← f.dist_map B D]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁] at mA mB
    rw [h₂] at mC mD
    exact ⟨pair_sq e₁ mA mB nAB, pair_sq e₂ mC mD nCD, cross_sq e₃ e₄ e₅ e₆ mA mC,
      cross_sq e₃ e₄ e₅ e₆ mA mD, cross_sq e₃ e₄ e₅ e₆ mB mC, cross_sq e₃ e₄ e₅ e₆ mB mD⟩
  · rw [h₁] at mA mB
    rw [h₂] at mC mD
    refine ⟨pair_sq e₂ mA mB nAB, pair_sq e₁ mC mD nCD, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm]
      exact cross_sq e₃ e₄ e₅ e₆ mC mA
    · rw [dist_comm]
      exact cross_sq e₃ e₄ e₅ e₆ mD mA
    · rw [dist_comm]
      exact cross_sq e₃ e₄ e₅ e₆ mC mB
    · rw [dist_comm]
      exact cross_sq e₃ e₄ e₅ e₆ mD mB

/-- Theorem 4 in the scale mu, with the case of equality as in the paper. The permutation
selects the opposite edges e = p0 p1 and e' = p2 p3. Equality holds if and only if some
isometry f of the space maps the tetrahedron onto mu D0 and takes e and e' to the two long
edges of mu D0 (its edges 01 and 23), in either order. -/
theorem sharp_congruence (s : Tet) (σ : Equiv.Perm (Fin 4)) {O : E} {μ : ℝ} (hμ : 0 < μ)
    (h : s.closedInterior ⊆ closedBall O μ) :
    let p := s.points ∘ σ
    volume.real s.closedInterior ≤
      μ^3 * (16/(15*√5)) * (1 + (π - dihedral (p 0) (p 1) (p 2) (p 3) -
        dihedral (p 2) (p 3) (p 0) (p 1))/5) ∧
    (volume.real s.closedInterior =
      μ^3 * (16/(15*√5)) * (1 + (π - dihedral (p 0) (p 1) (p 2) (p 3) -
        dihedral (p 2) (p 3) (p 0) (p 1))/5) ↔
      ∃ f : E ≃ᵃⁱ[ℝ] E, f '' s.closedInterior = convexHull ℝ (Set.range (D₀ μ)) ∧
        ((f '' {p 0, p 1} = {D₀ μ 0, D₀ μ 1} ∧ f '' {p 2, p 3} = {D₀ μ 2, D₀ μ 3}) ∨
          (f '' {p 0, p 1} = {D₀ μ 2, D₀ μ 3} ∧ f '' {p 2, p 3} = {D₀ μ 0, D₀ μ 1}))) := by
  dsimp only
  have hs := sharp s σ hμ h
  refine ⟨hs.1, hs.2.trans ⟨fun hc => ?_, fun ⟨f, _, hf⟩ => ?_⟩⟩
  · obtain ⟨f, hf⟩ := moves_vertices.mp hc
    refine ⟨f, ?_, Or.inl ⟨?_, ?_⟩⟩
    · have hr : f ∘ s.points = D₀ μ ∘ σ.symm := by
        funext j
        have hj := hf (σ.symm j)
        simpa using hj
      have himg : (f : E → E) '' convexHull ℝ (Set.range s.points) =
          convexHull ℝ ((f : E → E) '' Set.range s.points) :=
        AffineMap.image_convexHull f.toAffineEquiv.toAffineMap _
      rw [← s.convexHull_eq_closedInterior, himg, ← Set.range_comp, hr, EquivLike.range_comp]
    · rw [Set.image_insert_eq, Set.image_singleton, hf 0, hf 1]
    · rw [Set.image_insert_eq, Set.image_singleton, hf 2, hf 3]
  · have hinj : Function.Injective (s.points ∘ σ) := s.independent.injective.comp σ.injective
    have hc := (pattern_iff_congruent _ _ _ _ μ).mp
      (pattern_of_images f (hinj.ne (show (0 : Fin 4) ≠ 1 by decide))
        (hinj.ne (show (2 : Fin 4) ≠ 3 by decide)) hf)
    have hp : ![(s.points ∘ σ) 0, (s.points ∘ σ) 1, (s.points ∘ σ) 2, (s.points ∘ σ) 3] =
        s.points ∘ σ := by
      funext i
      fin_cases i
      all_goals rfl
    rwa [hp] at hc

end BCC
