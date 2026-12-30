import Density

/-! Lower density with multiplicity, and the congruence conclusion of
Theorem 1 with the cited rigidity result as an explicit input. -/
noncomputable section
open Finset Filter MeasureTheory Real
namespace P6

/-- A conventional cube of side 4/√5 with centres at the corners and
body centre, periodically repeated. -/
def Lambda3 : Set Space :=
  {y | ∃ b : Bool, ∀ i, ∃ n : ℤ, y i = (4/√5) * ((n : ℝ) + if b then 1/2 else 0)}

namespace Centres
variable (C : Centres)

/-- Total volume of intersections of the unit balls with the observation
window. Intersections from different centres are counted separately. -/
def mass (x : Space) (R : ℝ) :=
  ∑ p ∈ C.nearby x (R+1), volume.real (Metric.closedBall p 1 ∩ Metric.closedBall x R)

def coverRatio (x : Space) (R : ℝ) := C.mass x R / (ball * R^3)

def lowerDensity (x : Space) := liminf (C.coverRatio x) atTop

theorem outside {p x : Space} {R : ℝ} (hp : p ∈ C.points) (ho : p ∉ C.nearby x (R+1)) :
    Disjoint (Metric.closedBall p 1) (Metric.closedBall x R) := by
  apply Set.disjoint_left.mpr
  intro y hy hy'
  apply ho
  rw [C.mem_nearby]
  exact ⟨hp, by linarith [Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hy',
    dist_triangle_left p x y]⟩

theorem mass_bounds (x : Space) (R : ℝ) :
    C.N x (R-1) * ball ≤ C.mass x R ∧ C.mass x R ≤ C.N x (R+1) * ball := by
  have hvol : ∀ p : Space, volume.real (Metric.closedBall p 1) = ball := by
    intro p
    rw [volume_closed p (by norm_num : (0:ℝ) ≤ 1), one_pow, mul_one]
  have hsub : C.nearby x (R-1) ⊆ C.nearby x (R+1) := by
    intro p hp
    obtain ⟨ha,hb⟩ := C.mem_nearby.mp hp
    exact C.mem_nearby.mpr ⟨ha, by linarith⟩
  unfold mass N
  constructor
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => measureReal_nonneg))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hinc : Metric.closedBall p 1 ⊆ Metric.closedBall x R := by
      intro y hy
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y p x, (C.mem_nearby.mp hp).2, Metric.mem_closedBall.mp hy]
    rw [Set.inter_eq_left.mpr hinc, hvol]
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => (measureReal_mono Set.inter_subset_left
      measure_closedBall_lt_top.ne).trans_eq (hvol p)

theorem cover_upper (x : Space) : IsBoundedUnder (· ≤ ·) atTop (C.coverRatio x) := by
  apply isBoundedUnder_of_eventually_le (a := 216)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
  have hp : 0 < R := by linarith
  rw [coverRatio, div_le_iff₀ (mul_pos ball_pos (pow_pos hp 3))]
  have ha : (C.N x (R+1) : ℝ) ≤ 216 * R^3 := by
    have h₁ : (R+1+1)^3 ≤ (3*R)^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith only [h₁, C.count_bound x (r := R+1) (by linarith)]
  apply (C.mass_bounds x R).2.trans
  exact (mul_le_mul_of_nonneg_right ha ball_pos.le).trans_eq (by ring)

/-- Any fixed observation centre. The estimate before taking liminf is
uniform in that centre. -/
theorem theorem1_balls {c₂ : ℝ} (hc : 0 ≤ c₂) (h : C.HasPatches c₂) (x : Space) :
    5 * √5 * π / 24 ≤ C.lowerDensity x := by
  have hk : 0 ≤ c₁ c₂ := mul_nonneg
    (div_nonneg (mul_nonneg factor_pos.le hc) (by norm_num)) boundaryFactor_pos.le
  let A := 6*dB + c₁ c₂/ball
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) dB_pos.le) (div_nonneg hk ball_pos.le)
  change dB ≤ _
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le (C.cover_upper x).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop ((A + 3*dB)/ε)] with R hr hs
  have hp : 0 < R := by linarith
  have hs' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hs) (sq_nonneg R)
  have hn : (dB - ε)*R^3 ≤ C.N x (R-1) := by
    apply le_trans _ (C.unshift hk (C.uniform hc h) x (R := R-1) (by linarith))
    change _ ≤ dB * (R-1)^3 - A * (R-1)^2
    have h₁ : R^3 - 3*R^2 ≤ (R-1)^3 := by linarith
    have h₂ : (R-1)^2 ≤ R^2 := by linarith
    linarith only [hs', mul_le_mul_of_nonneg_left h₁ dB_pos.le,
      mul_le_mul_of_nonneg_left h₂ hA]
  rw [coverRatio, le_div_iff₀ (mul_pos ball_pos (pow_pos hp 3))]
  exact (le_of_eq (by ring : (dB-ε)*(ball*R^3) = (dB-ε)*R^3*ball)).trans
    ((mul_le_mul_of_nonneg_right hn ball_pos.le).trans (C.mass_bounds x R).1)

def CongruentBCC := ∃ e : Space ≃ᵢ Space, e '' C.points = Lambda3

end Centres

namespace Patch
variable (P : Patch)

/-- The cited rigidity result [A1, Lemma 8.4] is the last hypothesis.
Its premise concerns the periodic representatives supplied for C. -/
theorem theorem1_periodic (C : Centres)
    {D₀ : Fin P.tets → Prop} {long : Fin P.tets → Fin 6 → Prop}
    (h : P.Facts) (hp : P.Periodic) (href : P.Reference D₀ long) (n : ℕ) (v : ℝ)
    (ha : ∑ t, P.Ω t = 4*π*n) (hv : ∑ t, P.V t = v)
    (hvpos : 0 < v) (hd : (n : ℝ)/v = rhoB)
    (a1 : P.BccType D₀ long → C.CongruentBCC) : C.CongruentBCC :=
  a1 (P.periodic_equality h hp href n v ha hv hvpos hd)

end Patch

#print axioms Centres.theorem1_balls
#print axioms Patch.theorem1_periodic

end P6
