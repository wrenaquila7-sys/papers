import Mean

/-! The cell model and the pointwise part of Lemma 7.2. -/
noncomputable section
open Finset
open scoped Classical
namespace P6

abbrev J := Fin 6
abbrev Point := J → ℝ
def cube (s : Point) := ∀ j, -1 ≤ s j ∧ s j ≤ 1

/-- Parameter order t, h, z, h', z', a as in Section 7. -/
def angular (j : J) : Prop := j = 0 ∨ j = 1 ∨ j = 3

def kept (i j : J) : Prop := i < j ∧ ¬ (angular i ∧ angular j)

structure Model where
  c : ℝ
  ε : ℝ
  l : J → ℝ
  q : J → J → ℝ

namespace Model
variable (M : Model)

/-- Only the upper triangle of q is read. -/
def off (i j : J) := if i < j then M.q i j else 0
def keep (i j : J) := if kept i j then M.q i j else 0
def drop (i j : J) := if i < j ∧ angular i ∧ angular j then M.q i j else 0

def penalty (i : J) := (∑ j, |M.drop i j| / 2) + ∑ j, |M.drop j i| / 2

def diag (i : J) := M.q i i - M.penalty i

def eval (s : Point) :=
  M.c + (∑ i, M.l i * s i) + (∑ i, M.q i i * (s i)^2) +
  ∑ i, ∑ j, M.off i j * (s i * s j)

def flat (s : Point) :=
  M.c - M.ε + (∑ i, M.l i * s i) +
  (∑ i, ∑ j, M.keep i j * (s i * s j)) + ∑ i, min 0 (M.diag i)

theorem off_split (i j : J) : M.off i j = M.keep i j + M.drop i j := by
  by_cases h : i < j <;> by_cases a : angular i ∧ angular j <;>
    simp [off, keep, drop, kept, h, a]

theorem diagonal_bound {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (q : ℝ) :
    min 0 q ≤ q * x^2 := by
  have h : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  rcases le_total 0 q with hq | hq
  · exact (min_le_left _ _).trans (mul_nonneg hq (sq_nonneg _))
  · exact (min_le_right _ _).trans (by nlinarith)

theorem cross_bound (q x y : ℝ) :
    0 ≤ q * (x*y) + |q| / 2 * x^2 + |q| / 2 * y^2 := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y))]

/-- Charge half the absolute coefficient to each endpoint. The second
double sum is transposed so each dropped pair is counted exactly once. -/
theorem dropped_bound (s : Point) :
    0 ≤ (∑ i, ∑ j, M.drop i j * (s i * s j)) + ∑ i, M.penalty i * (s i)^2 := by
  have h : 0 ≤ ∑ i, ∑ j, (M.drop i j * (s i * s j) +
      |M.drop i j| / 2 * (s i)^2 + |M.drop i j| / 2 * (s j)^2) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => cross_bound _ _ _
  simp only [penalty, add_mul, sum_mul, sum_add_distrib] at h ⊢
  rw [sum_comm (f := fun i j => |M.drop j i| / 2 * (s i)^2)]
  linarith

theorem lower_enclosure {s : Point} (hc : cube s) : M.flat s ≤ M.eval s - M.ε := by
  have h₁ : (∑ i, min 0 (M.diag i)) ≤ ∑ i, M.diag i * (s i)^2 :=
    sum_le_sum fun i _ => diagonal_bound (hc i) _
  have h₂ := M.dropped_bound s
  simp only [diag, sub_mul, sum_sub_distrib] at h₁
  simp only [eval, off_split, add_mul, sum_add_distrib]
  unfold flat diag
  linarith

theorem lower {s : Point} {ψ : ℝ} (hc : cube s) (he : |ψ - M.eval s| ≤ M.ε) :
    M.flat s ≤ ψ :=
  (M.lower_enclosure hc).trans (by linarith [(abs_le.mp he).1])

end Model
end P6
