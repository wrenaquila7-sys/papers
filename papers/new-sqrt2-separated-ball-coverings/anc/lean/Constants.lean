import Base
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open Real
namespace P6

def m : ℝ := 1 / 10000
def rhoB : ℝ := 5 * √5 / 32
def dB : ℝ := 5 * √5 * π / 24
def ball : ℝ := 4*π/3
def mu : ℝ := dB * (5/12 + 25/(4*π) * (1-2/√3))
def factor : ℝ := 8 * mu / √27
def c₀ : ℝ := 8*mu*m / (3*√27)
def score (Ω V : ℝ) := √27 / (8*mu) * (Ω - 3*dB*V)

theorem m_pos : 0 < m := by norm_num [m]
theorem ball_pos : 0 < ball := by unfold ball; positivity
theorem rhoB_pos : 0 < rhoB := by unfold rhoB; positivity
theorem dB_pos : 0 < dB := by unfold dB; positivity
theorem density_constant : ball * rhoB = dB := by unfold ball rhoB dB; ring

theorem mu_pos : 0 < mu := by
  have hs : 5/3 < √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hp : 0 < 4*π := by positivity
  have ha : -1/5 < 1 - 2/√3 := by
    have : 2/√3 < 6/5 := (div_lt_iff₀ (by positivity : 0 < √3)).mpr (by linarith)
    linarith
  unfold mu
  refine mul_pos dB_pos ?_
  rw [div_mul_eq_mul_div, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hp]
  linarith [Real.pi_gt_three]

theorem factor_pos : 0 < factor := by
  unfold factor
  have := mu_pos
  positivity

theorem c₀_eq : c₀ = factor * m / 3 := by unfold c₀ factor; ring
theorem c₀_pos : 0 < c₀ := by rw [c₀_eq]; exact div_pos (mul_pos factor_pos m_pos) (by norm_num)

theorem score_identity (Ω V : ℝ) : factor * score Ω V = Ω - 3*dB*V := by
  have h := mu_pos.ne'
  have hs : √27 ≠ 0 := by positivity
  unfold factor score
  field_simp

end P6
