import Joint
import Costs

noncomputable section
open Finset
namespace P6

theorem unit_discrete {a : ℤ} {t : ℝ} (ht : (a : ℝ) ≤ t ∧ t ≤ (a : ℝ) + 1)
    (hh : Whole (2*t)) : unitCoord a t = -1 ∨ unitCoord a t = 1 ∨ unitCoord a t = 0 := by
  obtain ⟨z,hz⟩ := hh
  have lo : 2*a ≤ z := by
    have : 2 * (a : ℝ) ≤ z := by linarith
    exact_mod_cast this
  have hi : z ≤ 2*a+2 := by
    have : (z : ℝ) ≤ 2 * (a : ℝ)+2 := by linarith
    exact_mod_cast this
  have hz' : z = 2*a ∨ z = 2*a+2 ∨ z = 2*a+1 := by omega
  unfold unitCoord
  rcases hz' with rfl | rfl | rfl <;> push_cast at hz
  · left; linarith
  · right; left; linarith
  · right; right; linarith

theorem mid_free {a : ℤ} {t : ℝ} (ht : (a : ℝ) ≤ t ∧ t ≤ (a : ℝ) + 1)
    (hh : Whole (2*t)) : (if unitCoord a t = 0 then 1 else 0 : ℕ) = free t := by
  by_cases h : Whole t
  · rw [free_zero.mpr h]
    obtain ⟨z,rfl⟩ := h
    have he : unitCoord a z ≠ 0 := by
      intro h
      unfold unitCoord at h
      have he : 2*(z-a) = 1 := by
        have : 2*((z : ℝ)-a) = 1 := by linarith
        exact_mod_cast this
      omega
    simp [he]
  · have he := unit_discrete ht hh
    unfold unitCoord at he
    rcases he with he | he | he
    · exact (h ⟨a, by linarith⟩).elim
    · exact (h ⟨a+1, by push_cast; linarith⟩).elim
    · simp [unitCoord, he, free, h]

def midCount (s : Point) : ℕ :=
  (if s 1 = 0 then 1 else 0) + (if s 3 = 0 then 1 else 0) + (if s 0 = 0 then 1 else 0)

variable {k : ℕ} [NeZero k] {g : Grid k} {x : Angles k}

theorem rounded_cell (hx : Rounded g x) (u : Choices k) (i : Fin k) :
    Discrete (cell g i x (sample u)) ∧
    (midCount (cell g i x (sample u)) = 0 ∨
      (midCount (cell g i x (sample u)) = 2 ∧ loss x i = 0)) := by
  constructor
  · intro j
    by_cases hj : angular j
    · rw [and_iff_right hj]
      rcases hj with rfl | rfl | rfl
      exacts [unit_discrete (hx.gap i) (hx.half i).2, unit_discrete (hx.width i) (hx.half i).1,
        unit_discrete (hx.width (i+1)) (hx.half (i+1)).1]
    · rw [nonangular_cell _ _ _ _ hj]
      unfold sample endpoint
      split <;> simp
  · have he : midCount (cell g i x (sample u)) = incidence x i := by
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (mid_free (hx.width i) (hx.half i).1) (mid_free (hx.width (i+1)) (hx.half (i+1)).1))
        (mid_free (hx.gap i) (hx.half i).2)
    rw [he]
    exact hx.triples i

/-- The expectation in Section 7, with the joint law constructed here. -/
theorem expectation (hk : 3 ≤ k) (hx : Admits g x) {r : Aux k → ℝ} (hr : InBox r)
    (A : Fin k → CellExpr) (v : Fin k → Point → J → Bool) (c : Fin k → ℝ)
    (hl : ∀ i, (A i).low (cell g i x r) ≤ c i) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Law Ω) (X : Ω → Angles k) (u : Ω → Choices k),
      (∀ ω, Rounded g (X ω)) ∧
      (∀ i, Moments p (fun ω => cell g i (X ω) (sample (u ω))) (cell g i x r)) ∧
      p.mean (fun ω => ((∑ i, stateCost (A i) (v i) (cell g i (X ω) (sample (u ω)))) : ℤ)) ≤
        scale * ∑ i, c i := by
  obtain ⟨Ω, fin, p, X, hs, hw, ht⟩ := angle_law hk hx
  refine ⟨Ω × Choices k, inferInstance, p.prod (ends hr), fun ω => X ω.1, Prod.snd,
    fun ω => hs ω.1, fun i => joint_moments hk g i hr hw ht, ?_⟩
  simp only [Int.cast_sum]
  rw [Law.sum, mul_sum]
  refine sum_le_sum fun i _ => member_expect (A i) (v i) (in_cell hx hr i)
    (joint_moments hk g i hr hw ht) (fun ω => (rounded_cell (hs ω.1) ω.2 i).1) (hl i)

end P6
