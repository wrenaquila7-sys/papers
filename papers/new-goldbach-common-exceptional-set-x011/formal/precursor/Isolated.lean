import Mathlib

/- Statements elaborated with Mathlib only. -/
namespace Independent
open Finset Filter
open scoped Classical
def adj : Prop :=
  ∃ T : ℕ, ∀ X : ℕ, X ≥ T →
    ((Ico X (2 * X)).filter fun m =>
      Even m ∧ (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q) ∧
        (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m + 2 = p + q)).card ^ 9 ≤ X

def singles : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 / 9 ∧
    (∀ᶠ X : ℕ in atTop,
       (((Ico X (2 * X)).filter fun m => Even m ∧
           ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q).card : ℝ) ≤ (X:ℝ)^t) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
       (((Icc 4 N).filter fun m => Even m ∧
           ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q).card : ℝ) ≤ C * (N:ℝ)^t

def dirichlet : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2

end Independent
