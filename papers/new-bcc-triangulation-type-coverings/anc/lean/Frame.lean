import Cross

/-! Recognize equality from the three orthogonal vectors, and connect the
six squared lengths to metric congruence with the given coordinates. -/

noncomputable section
namespace BCC
open Real
open scoped RealInnerProductSpace Congruent

def frame (u v w : E) (μ : ℝ) : Prop :=
  ‖u‖^2 = 16*μ^2/5 ∧ ‖v‖^2 = 16*μ^2/5 ∧ ‖w‖^2 = 16*μ^2/5 ∧
  ⟪u,v⟫ = 0 ∧ ⟪u,w⟫ = 0 ∧ ⟪v,w⟫ = 0

def pattern (A B C D : E) (μ : ℝ) : Prop :=
  dist A B ^ 2 = 16*μ^2/5 ∧ dist C D ^ 2 = 16*μ^2/5 ∧
  dist A C ^ 2 = 12*μ^2/5 ∧ dist A D ^ 2 = 12*μ^2/5 ∧
  dist B C ^ 2 = 12*μ^2/5 ∧ dist B D ^ 2 = 12*μ^2/5

theorem frame_iff_pattern (A B C D : E) (μ : ℝ) :
    frame (B-A) (D-C) (C+D-(A+B)) μ ↔ pattern A B C D μ := by
  simp only [frame, pattern, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_comm]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith

lemma pattern_D₀ (μ : ℝ) :
    pattern (D₀ μ 0) (D₀ μ 1) (D₀ μ 2) (D₀ μ 3) μ := by
  norm_num [pattern, D₀, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  field_simp
  ring_nf
  norm_num
  constructor <;> ring

theorem pattern_iff_congruent (A B C D : E) (μ : ℝ) :
    pattern A B C D μ ↔ ![A,B,C,D] ≅ D₀ μ := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := pattern_D₀ μ
  rw [congruent_iff_dist_eq]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    intro i j
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    fin_cases i <;> fin_cases j <;> norm_num [h₁,h₂,h₃,h₄,h₅,h₆,e₁,e₂,e₃,e₄,e₅,e₆]
    all_goals
      rw [dist_comm, dist_comm (D₀ μ _)]
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      simp only [h₁,h₂,h₃,h₄,h₅,h₆,e₁,e₂,e₃,e₄,e₅,e₆]
  · intro h
    exact ⟨(congrArg (· ^ 2) (h 0 1)).trans e₁, (congrArg (· ^ 2) (h 2 3)).trans e₂,
      (congrArg (· ^ 2) (h 0 2)).trans e₃, (congrArg (· ^ 2) (h 0 3)).trans e₄,
      (congrArg (· ^ 2) (h 1 2)).trans e₅, (congrArg (· ^ 2) (h 1 3)).trans e₆⟩

theorem frame_iff_congruent (A B C D : E) (μ : ℝ) :
    frame (B-A) (D-C) (C+D-(A+B)) μ ↔ ![A,B,C,D] ≅ D₀ μ :=
  (frame_iff_pattern A B C D μ).trans (pattern_iff_congruent A B C D μ)

end BCC
