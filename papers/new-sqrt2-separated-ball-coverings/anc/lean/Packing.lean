import Constants
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Concrete packing estimates in Euclidean three-space for the boundary
error and the coboundedness required by the real-valued liminf. -/
noncomputable section
open Finset MeasureTheory Real
namespace P6
abbrev Space := EuclideanSpace ℝ (Fin 3)

structure Centres where
  points : Set Space
  sep : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → √2 ≤ dist x y

theorem volume_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = ball * r^3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  unfold ball
  ring

theorem volume_closed (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = ball * r^3 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  unfold ball
  ring

namespace Centres
variable (C : Centres)

/-- Open balls of radius 1/2 suffice (a little smaller than in the paper). -/
theorem pack (s : Finset Space) (hs : ↑s ⊆ C.points) {U : Set Space}
    (hu : ∀ y ∈ s, Metric.ball y (1/2) ⊆ U) (hfin : volume U ≠ ⊤) :
    (s.card : ℝ) * (ball * (1/2)^3) ≤ volume.real U := by
  have hd : Set.PairwiseDisjoint (↑s : Set Space) (fun y => Metric.ball y (1/2)) := by
    intro a ha b hb hn
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    have h := C.sep a (hs ha) b (hs hb) hn
    have h₀ : (1:ℝ) ≤ √2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [Metric.mem_ball.mp h₁, Metric.mem_ball.mp h₂, dist_triangle_left a b z]
  have sub : (⋃ y ∈ s, Metric.ball y (1/2)) ⊆ U :=
    Set.iUnion₂_subset fun y hy => hu y hy
  have h := measureReal_mono sub hfin
  rw [measureReal_biUnion_finset hd (fun _ _ => Metric.isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  simpa only [volume_ball _ (by norm_num : (0:ℝ) ≤ 1/2), sum_const, nsmul_eq_mul] using h

theorem finite_bound {x : Space} {r : ℝ} (hr : 0 ≤ r) {s : Finset Space}
    (hs : ↑s ⊆ C.points ∩ Metric.closedBall x r) :
    (s.card : ℝ) ≤ 8 * (r+1)^3 := by
  have hu : ∀ y ∈ s, Metric.ball y (1/2) ⊆ Metric.ball x (r+1) := by
    intro y hy z hz
    rw [Metric.mem_ball]
    linarith [Metric.mem_ball.mp hz, Metric.mem_closedBall.mp (hs hy).2, dist_triangle z y x]
  have h := C.pack s (fun _ hi => (hs hi).1) hu measure_ball_lt_top.ne
  rw [volume_ball _ (by linarith)] at h
  apply le_of_mul_le_mul_left _ ball_pos
  linarith

theorem local_finite (x : Space) (r : ℝ) : (C.points ∩ Metric.closedBall x r).Finite := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (8 * (max r 0 + 1)^3)
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq h n
  have h' : ↑s ⊆ C.points ∩ Metric.closedBall x (max r 0) :=
    fun _ hi => ⟨(hs hi).1, Metric.closedBall_subset_closedBall (le_max_left _ _) (hs hi).2⟩
  have := C.finite_bound (le_max_right _ _) h'
  rw [he] at this
  exact hn.not_ge this

def nearby (x : Space) (r : ℝ) := (C.local_finite x r).toFinset
def N (x : Space) (r : ℝ) := (C.nearby x r).card

theorem mem_nearby {x y : Space} {r : ℝ} :
    y ∈ C.nearby x r ↔ y ∈ C.points ∧ dist y x ≤ r := by
  simp [nearby, Metric.mem_closedBall]

theorem count_bound (x : Space) {r : ℝ} (hr : 0 ≤ r) : (C.N x r : ℝ) ≤ 8 * (r+1)^3 :=
  C.finite_bound (x := x) hr (by simp [nearby])

theorem neighbours (x : Space) : (C.nearby x 2).card ≤ 216 := by
  have h := C.count_bound x (r := 2) (by norm_num)
  norm_num only [show 8 * ((2:ℝ)+1)^3 = 216 by norm_num] at h
  exact_mod_cast h

def shell (x : Space) (r : ℝ) := (C.nearby x (r+2)).filter fun y => r < dist y x

theorem mem_shell {x y : Space} {r : ℝ} :
    y ∈ C.shell x r ↔ (y ∈ C.points ∧ dist y x ≤ r+2) ∧ r < dist y x := by
  rw [shell, mem_filter, mem_nearby]

theorem shell_bound (x : Space) {r : ℝ} (hr : 1 ≤ r) :
    ((C.shell x r).card : ℝ) ≤ 512 * r^2 := by
  let U := Metric.ball x (r+3) \ Metric.ball x (r-1)
  have hu : ∀ y ∈ C.shell x r, Metric.ball y (1/2) ⊆ U := by
    intro y hy z hz
    obtain ⟨⟨_,ha⟩,hb⟩ := C.mem_shell.mp hy
    have := Metric.mem_ball.mp hz
    constructor
    · rw [Metric.mem_ball]; linarith [dist_triangle z y x]
    · rw [Metric.mem_ball]; linarith [dist_triangle_left y x z]
  have hf : volume U ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne
  have h := C.pack (C.shell x r) (fun _ hi => (C.mem_shell.mp hi).1.1) hu hf
  have hsub : Metric.ball x (r-1) ⊆ Metric.ball x (r+3) := Metric.ball_subset_ball (by linarith)
  unfold U at h
  rw [measureReal_sdiff hsub Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne,
    volume_ball _ (by linarith), volume_ball _ (by linarith)] at h
  have h' : ((C.shell x r).card : ℝ) ≤ 8 * ((r+3)^3 - (r-1)^3) := by
    apply le_of_mul_le_mul_left _ ball_pos
    linarith
  exact h'.trans (by nlinarith [sq_nonneg (r-1)])

end Centres
end P6
