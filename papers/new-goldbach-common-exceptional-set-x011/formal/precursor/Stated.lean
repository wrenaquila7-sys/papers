import Mathlib

namespace Stated
open Finset Filter
open scoped Classical

def Counts (t : ℝ) : Prop :=
  (∀ᶠ X : ℕ in atTop,
     (((Ico X (2 * X)).filter fun m => Even m ∧
         ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q).card : ℝ) ≤ (X:ℝ)^t) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
     (((Icc 4 N).filter fun m => Even m ∧
         ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q).card : ℝ) ≤ C * (N:ℝ)^t

end Stated
