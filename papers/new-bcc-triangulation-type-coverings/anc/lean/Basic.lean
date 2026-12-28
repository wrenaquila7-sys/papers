import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Topology.MetricSpace.Congruence

/-! Objects for Theorem 4. The labelling chooses the opposite edges AB and CD. -/
noncomputable section
namespace BCC
open Real InnerProductGeometry
open scoped RealInnerProductSpace Matrix Congruent

abbrev E := EuclideanSpace ℝ (Fin 3)

def cross (u v : E) : E := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Ordinary unsigned volume via the scalar triple product. -/
def tetVol (A B C D : E) : ℝ :=
  |⟪cross (B - A) (C - A), D - A⟫| / 6

/-- Interior dihedral at AB. Crossing both rays with the *same* oriented edge
rotates their perpendicular projections a quarter turn and scales by |AB|. -/
def dihedral (A B C D : E) : ℝ :=
  angle (cross (B - A) (C - A)) (cross (B - A) (D - A))

def d₀ : ℝ := 16 / (15 * √5)

def D₀ (μ : ℝ) : Fin 4 → E :=
  ![WithLp.toLp 2 ![2 * μ / √5, 0, μ / √5],
    WithLp.toLp 2 ![-(2 * μ / √5), 0, μ / √5],
    WithLp.toLp 2 ![0, 2 * μ / √5, -(μ / √5)],
    WithLp.toLp 2 ![0, -(2 * μ / √5), -(μ / √5)]]

def bound (μ : ℝ) (A B C D : E) : ℝ :=
  μ ^ 3 * d₀ * (1 + (π - dihedral A B C D - dihedral C D A B) / 5)

/-- The labelled statement, with the scale included. -/
def OppositeEdge : Prop :=
  ∀ (A B C D O : E) (μ : ℝ), 0 < μ → 0 < tetVol A B C D →
    dist A O ≤ μ → dist B O ≤ μ → dist C O ≤ μ → dist D O ≤ μ →
    tetVol A B C D ≤ bound μ A B C D ∧
      (tetVol A B C D = bound μ A B C D ↔ ![A, B, C, D] ≅ D₀ μ)

end BCC
