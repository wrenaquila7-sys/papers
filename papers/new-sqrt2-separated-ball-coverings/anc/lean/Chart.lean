import Fans

/-! Connect physical angles, heights and the half-axis with the
coordinates in Proposition 7.3. Q = 0 is the ordinary grid. -/
noncomputable section
open Finset Real
namespace P6

structure Chart (f : Fan) [NeZero f.n] where
  a : ℝ
  z : Fin f.n → ℝ
  h : Fin f.n → ℝ
  upper : ∀ i, f.t i ≤ h i + h (i+1)

structure Run (k : ℕ) where
  C : Cells k
  N : ℤ
  Npos : 0 < N
  Q : ℤ
  offset : Q = 0 ∨ k = 4
  total : C.total = 2*N-Q
  zUnit : ℝ
  zPos : 0 < zUnit
  lo : ℝ
  hi : ℝ

def axisCoord (lo hi a : ℝ) := (2*a - (lo+hi))/(hi-lo)
def axisValue (lo hi s : ℝ) := (lo+hi+(hi-lo)*s)/2

theorem axis_bounds {lo hi a : ℝ} (h : lo ≤ a ∧ a ≤ hi) :
    (-1 ≤ axisCoord lo hi a ∧ axisCoord lo hi a ≤ 1) ∧
    axisValue lo hi (axisCoord lo hi a) = a := by
  unfold axisCoord axisValue
  rcases lt_or_eq_of_le (h.1.trans h.2) with hlt | he
  · have hp := sub_pos.mpr hlt
    rw [le_div_iff₀ hp, div_le_iff₀ hp, mul_div_cancel₀ _ hp.ne']
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩
  · subst hi
    rw [sub_self, div_zero, zero_mul]
    exact ⟨⟨by norm_num, by norm_num⟩, by linarith⟩

theorem axis_end (lo hi : ℝ) (b : Bool) :
    axisValue lo hi (endpoint b) = if b then hi else lo := by
  cases b <;> simp [axisValue, endpoint]; ring

theorem height_end (z : ℤ) (b : Bool) :
    unitCoord z (heightEnd z b) = endpoint b := by
  cases b <;> simp [heightEnd, unitCoord, endpoint]; ring

namespace Run
variable {f : Fan} [NeZero f.n] (R : Run f.n) (H : Chart f)

def indices : Angles f.n :=
  (fun i => R.N * H.h i / π - R.Q / 8, fun i => R.N * f.t i / π - R.Q / 4)

def aux : Aux f.n → ℝ
  | none => axisCoord R.lo R.hi H.a
  | some i => unitCoord (R.C.z₀ i) (H.z i / R.zUnit)

/-- The only geometric and analytic preconditions after selecting
the chart and a run. A cost expression need only bound c at this point. -/
structure Contains : Prop where
  axis : R.lo ≤ H.a ∧ H.a ≤ R.hi
  widths : ∀ i, (R.C.α i : ℝ) ≤ (R.indices H).1 i ∧ (R.indices H).1 i ≤ (R.C.α i : ℝ)+1
  gaps : ∀ i, (R.C.β i : ℝ) ≤ (R.indices H).2 i ∧ (R.indices H).2 i ≤ (R.C.β i : ℝ)+1
  heights : ∀ i, (R.C.z₀ i : ℝ) ≤ H.z i / R.zUnit ∧ H.z i / R.zUnit ≤ (R.C.z₀ i : ℝ)+1
  costs : ∀ i, ∃ v, (R.C.A i).Value (cell R.C.toGrid i (R.indices H) (R.aux H)) v ∧ v ≤ f.cost i

theorem index_loss (i : Fin f.n) :
    loss (R.indices H) i = (R.N : ℝ) / π * (H.h i + H.h (i+1) - f.t i) := by
  unfold loss indices
  dsimp
  ring

theorem index_total : ∑ i, (R.indices H).2 i = (R.C.total : ℝ) := by
  have hq : (f.n : ℝ) * ((R.Q : ℝ)/4) = R.Q := by
    rcases R.offset with he | he
    · rw [he]; simp
    · rw [show (f.n : ℝ) = 4 by exact_mod_cast he]; ring
  simp only [indices, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum, f.total,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, R.total, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  rw [div_eq_mul_inv, ← mul_assoc] at hq
  rw [hq]
  have hp := Real.pi_pos.ne'
  field_simp

theorem containsFan (h : R.Contains H) :
    ContainsFan R.C (R.indices H) (R.aux H) f.cost := by
  refine ⟨⟨h.widths, h.gaps, ?_, R.index_total H⟩, ?_, ?_⟩
  · intro i
    have hN : 0 < (R.N : ℝ) := by exact_mod_cast R.Npos
    apply sub_nonneg.mp
    change 0 ≤ loss (R.indices H) i
    rw [R.index_loss H]
    exact mul_nonneg (div_pos hN Real.pi_pos).le (sub_nonneg.mpr (H.upper i))
  · rintro (_ | i)
    · exact (axis_bounds h.axis).1
    · exact unit_bounds (h.heights i)
  · intro i
    obtain ⟨_,he,hle⟩ := h.costs i
    exact (CellExpr.low_le he).trans hle

/-- Physical-coordinate form of Proposition 7.3 with the exact costs in
Section 7. Set Q = 0 for 2N, or use 2N-Q for the degree-four offset. -/
theorem bad_walk (h : R.Contains H) (M : Marking f.n)
    (hm : Required M) (_match : M.mark = f.marked) (hv : ¬Target f.cost) :
    ∃ w : Walk f.n, FromCells R.C M w ∧ (∀ i, LocalArc R.C M i w.side
      (w.node i) (w.node (i+1)) (w.arc i)) ∧ Bad (2*R.N-R.Q) w := by
  obtain ⟨w,hw,_,hb⟩ := proposition73 M hm f.cost hv R.C _ _ (R.containsFan H h)
  rw [R.total] at hb
  exact ⟨w,hw,realized_arc hw,hb⟩

#print axioms bad_walk

end Run
end P6
