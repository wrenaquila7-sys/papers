import Quadratic

noncomputable section
open Finset
namespace P6

/-- The exact moment conditions needed from the rounding law. The
angular coordinates need not be independent of one another. -/
structure Moments {Ω : Type} [Fintype Ω] (p : Law Ω) (S : Ω → Point) (s : Point) : Prop where
  first : ∀ i, p.mean (fun ω => S ω i) = s i
  mixed : ∀ i j, kept i j → p.mean (fun ω => S ω i * S ω j) = s i * s j

def AngularAffine (f : Point → ℝ) := ∀ x y : Point, (∀ i, ¬angular i → x i = y i) →
  ∀ a b : ℝ, a+b = 1 → f (a • x + b • y) = a*f x + b*f y

namespace Model
variable {Ω : Type} [Fintype Ω] {p : Law Ω} {S : Ω → Point} {s : Point} (M : Model)

theorem mean_flat (hm : Moments p S s) : p.mean (fun ω => M.flat (S ω)) = M.flat s := by
  have pair : ∀ i j, p.mean (fun ω => M.keep i j * (S ω i * S ω j)) =
      M.keep i j * (s i * s j) := by
    intro i j
    rw [p.mul]
    by_cases h : kept i j
    · rw [hm.mixed i j h]
    · simp [keep, h]
  unfold flat
  rw [p.add, p.add, p.add, p.const, p.const, p.sum, p.sum]
  simp_rw [p.sum, pair, p.mul, hm.first]

theorem pair_affine {x y : Point} (h : ∀ i, ¬angular i → x i = y i)
    {a b : ℝ} (hab : a+b=1) (i j : J) :
    M.keep i j * ((a • x + b • y) i * (a • x + b • y) j) =
    a * (M.keep i j * (x i * x j)) + b * (M.keep i j * (y i * y j)) := by
  by_cases hk : kept i j
  · have he : ∀ l, ¬angular l → (a • x + b • y) l = y l := by
      intro l hl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h l hl, ← add_mul, hab, one_mul]
    by_cases hi : angular i
    · have hj := fun hj => hk.2 ⟨hi, hj⟩
      rw [he j hj, h j hj]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [he i hi, h i hi]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · simp [keep, hk]

theorem affine_flat : AngularAffine M.flat := by
  intro x y h a b hab
  have lin : ∀ i, M.l i * (a • x + b • y) i = a*(M.l i*x i) + b*(M.l i*y i) := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [flat, lin, M.pair_affine h hab, sum_add_distrib, ← mul_sum]
  have hc : ∀ u : ℝ, a*u + b*u = u := fun u => by rw [← add_mul, hab, one_mul]
  linarith only [hc (M.c-M.ε), hc (∑ i, min 0 (M.diag i))]

end Model

/-- Lemma 7.2. Feasibility is used only for the cube bounds and the
enclosure at s. There is no enclosure hypothesis at the rounded states. -/
theorem lemma72 {Ω : Type} [Fintype Ω] {p : Law Ω} {S : Ω → Point}
    {s : Point} {ψ : Point → ℝ} (M : Model) (hc : cube s)
    (he : |ψ s - M.eval s| ≤ M.ε) (hm : Moments p S s) :
    M.flat s ≤ ψ s ∧ p.mean (fun ω => M.flat (S ω)) = M.flat s ∧ AngularAffine M.flat :=
  ⟨M.lower hc he, M.mean_flat hm, M.affine_flat⟩

#print axioms lemma72

end P6
