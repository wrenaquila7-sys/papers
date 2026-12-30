import Base

/-! Finite laws. All their outcomes, including any zero-weight outcomes,
will satisfy the relevant support conditions. -/
noncomputable section
open Finset
namespace P6

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace Law
variable {Ω Δ : Type} [Fintype Ω] [Fintype Δ] (p : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ ω, p.w ω * f ω

theorem const (c : ℝ) : p.mean (fun _ => c) = c := by
  simp [mean, ← sum_mul, p.total]

theorem add (f g : Ω → ℝ) :
    p.mean (fun ω => f ω + g ω) = p.mean f + p.mean g := by
  simp [mean, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    p.mean (fun ω => f ω - g ω) = p.mean f - p.mean g := by
  simp [mean, mul_sub, sum_sub_distrib]

theorem mul (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun ω => c * f ω) = c * p.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem mul_right (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun ω => f ω * c) = p.mean f * c := by
  simp [mean, ← mul_assoc, sum_mul]

theorem sum {ι : Type} [Fintype ι] (f : ι → Ω → ℝ) :
    p.mean (fun ω => ∑ i, f i ω) = ∑ i, p.mean (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : p.mean f ≤ p.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem exists_le (f : Ω → ℝ) : ∃ ω, f ω ≤ p.mean f := by
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra h
    have := p.total
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at this
    norm_num at this
  obtain ⟨a,_,h⟩ := exists_min_image univ f hn
  exact ⟨a, (p.const (f a)).symm.le.trans (p.mono (g := f) fun i => h i (mem_univ _))⟩

def prod (q : Law Δ) : Law (Ω × Δ) where
  w u := p.w u.1 * q.w u.2
  nonneg u := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← sum_mul_sum, p.total, q.total, mul_one]

theorem independent (q : Law Δ) (f : Ω → ℝ) (g : Δ → ℝ) :
    (p.prod q).mean (fun u => f u.1 * g u.2) = p.mean f * q.mean g := by
  simp only [mean, prod, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem left (q : Law Δ) (f : Ω → ℝ) :
    (p.prod q).mean (fun u => f u.1) = p.mean f := by
  simpa [q.const] using p.independent q f (fun _ => 1)

theorem right (q : Law Δ) (f : Δ → ℝ) :
    (p.prod q).mean (fun u => f u.2) = q.mean f := by
  simpa [p.const] using p.independent q (fun _ => 1) f

end Law
end P6
