import Stated
import Simultaneous
import Energy
import Trial

namespace NinthRoot
open Finset Filter AdjacentPair
open scoped Classical

theorem count_match {t : ℝ} : Bound t → Stated.Counts t := by
  have eq_block (X : ℕ) : block X =
      (Ico X (2 * X)).filter fun m => Even m ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q := by
    ext m
    unfold block
    exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
  have eq_cumulative (N : ℕ) : exceptions N =
      (Icc 4 N).filter fun m => Even m ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q := by
    ext m
    unfold exceptions
    exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
  intro h
  unfold Bound at h
  simp only [eq_block, eq_cumulative] at h
  exact h

theorem long_floor {δ s : ℝ} {n : ℕ} {t : Finset (Fin n)} {x : Fin n → ℝ}
    (h : Shares.long δ t x) (hs : 1/9 - δ/10 ≤ s) :
    δ ≤ 1/24 ∧ 77/720 ≤ s := by
  simp only [Shares.long] at h
  constructor <;> linarith [h.1,h.2.1]

theorem counts (h : Independent.dirichlet) {t : ℝ} (ht : 19999999999/180000000000 < t) :
    Stated.Counts t :=
  count_match (every_power (fun q _ χ _ => h q χ) (by rw [show Shares.Fixed.rough = 19999999999/180000000000 by norm_num [Shares.Fixed.rough,Shares.Fixed.margin]]; exact ht))

theorem explicit_counts (h : Independent.dirichlet) : Stated.Counts (1/9 - 5/10^12) :=
  count_match (explicit_grh h)

theorem all_results (h : Independent.dirichlet) :
    (∀ t : ℝ, 19999999999/180000000000 < t → Stated.Counts t) ∧
    Stated.Counts (1/9 - 5/10^12) ∧
    (∀ t : ℝ, 19999999999/180000000000 < t → t ≤ 1/9 →
      simBound t ((t - 19999999999/180000000000)/160)) ∧
    simBound (1/9 - 5/10^12) (1/(288*10^12)) ∧
    (∀ t ε : ℝ, 19999999999/180000000000 < t → 0 < ε → ∀ k : ℕ, Structured t ε k) ∧
    (∀ t : ℝ, 19999999999/180000000000 < t → ∀ k : ℕ, EnergyBound t k) ∧
    (∀ t : ℝ, 19999999999/180000000000 < t → ∀ k : ℕ, ProgressionBound t k) := by
  have he : Shares.Fixed.rough = 19999999999/180000000000 := by
    norm_num [Shares.Fixed.rough,Shares.Fixed.margin]
  have hh : PrimitiveDirichletLZerosOnLine := fun q _ χ _ => h q χ
  refine ⟨fun _ => counts h,explicit_counts h,?_,explicit_sim_grh h,?_,?_,?_⟩
  · rw [← he];exact fun _ => simultaneous hh
  · rw [← he];exact fun _ _ => structured hh
  · rw [← he];exact fun _ => energy hh
  · rw [← he];exact fun _ => progression hh

end NinthRoot
#print axioms NinthRoot.long_floor
#print axioms NinthRoot.explicit_counts
#print axioms NinthRoot.all_results
