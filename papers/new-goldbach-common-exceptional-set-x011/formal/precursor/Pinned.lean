import Results
import Main

namespace NinthRoot
open AdjacentPair

theorem pinned_counts : Stated.Counts (1/9 - 5/10^12) :=
  explicit_counts LFunction_eq_zero_re

theorem pinned : 
    (∀ t : ℝ, 19999999999/180000000000 < t → Stated.Counts t) ∧
    Stated.Counts (1/9 - 5/10^12) ∧
    (∀ t : ℝ, 19999999999/180000000000 < t → t ≤ 1/9 →
      simBound t ((t - 19999999999/180000000000)/160)) ∧
    simBound (1/9 - 5/10^12) (1/(288*10^12)) ∧
    (∀ t ε : ℝ, 19999999999/180000000000 < t → 0 < ε → ∀ k : ℕ, Structured t ε k) ∧
    (∀ t : ℝ, 19999999999/180000000000 < t → ∀ k : ℕ, EnergyBound t k) ∧
    (∀ t : ℝ, 19999999999/180000000000 < t → ∀ k : ℕ, ProgressionBound t k) :=
  all_results LFunction_eq_zero_re

end NinthRoot
#print axioms NinthRoot.pinned_counts
#print axioms NinthRoot.pinned
