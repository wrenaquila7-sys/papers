import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFinal

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   Recover unrounded slack using BatchSharesScore5 and SharesClosing. -/

namespace AdjacentPair.Shares
open Finset Filter MeasureTheory Cone
open scoped Classical Topology
noncomputable section

namespace Projection
theorem cost_high (h : (∫ x, high x) < 14802/1000000)
    (h₄ : part 4 ≤ 17831/1000000) : AdjacentPair.Shares.charge (fourMarks + 1) < 1 - 226/1000000 := by
  have he : charge (fourMarks + 1) = ∑ d ∈ Icc 1 7, lump d := by
    unfold charge lump
    apply sum_congr rfl
    intro d _
    apply setIntegral_congr_fun (measurableSet_domain _ _)
    intro z _
    simp only [Pi.add_apply,Pi.one_apply]
    rw [add_comm (1:ℝ)]
  rw [he,show (Icc 1 7 : Finset ℕ) = {1,2,3,4,5,6,7} by decide]
  norm_num [lump_eq (d := 1) (by decide),lump_eq (d := 2) (by decide),
    lump_eq (d := 3) (by decide),lump_eq (d := 4) le_rfl]
  linarith only [h,high_ge,h₄,Four.part_three,Three.part_two,part_one]

theorem cost_ratio {B : (Fin 5 → ℝ) → Prop} {F : (Fin 5 → ℝ) → ℝ} {M a : ℕ}
    (h : RatioBound B F M a)
    (hc : ∀ᵐ z, z ∈ window → B (complete z) ∧ high z ≤ F (complete z))
    (ha : (a:ℝ) / M < 720 * (14802/1000000))
    (h₄ : part 4 ≤ 17831/1000000) : AdjacentPair.Shares.charge (fourMarks + 1) < 1 - 226/1000000 := by
  apply cost_high _ h₄
  obtain ⟨g,hg,hgn,hp,hg'⟩ := h
  suffices h' : ∀ᵐ x, ray 2 high (split x) ≤ g x by
    have he := (radial_bound 2 high_meas high_nonneg hg h').trans_lt (hp.trans_lt ha)
    norm_num [Nat.factorial] at he
    linarith
  filter_upwards [ae_norm hc] with x hx
  let r := (split x).2
  let z := r⁻¹ • (split x).1
  have hn : 0 ≤ g x := hgn x
  change kernel 2 r * high z ≤ _
  by_cases hr : 0 < r
  swap
  · have hk : kernel 2 r = 0 := by
      rcases (le_of_not_gt hr).eq_or_lt with h | h
      · simp [kernel,h]
      · simp [kernel,h.not_ge]
    simpa only [hk,zero_mul] using hn
  by_cases hz : z ∈ window
  swap
  · simp only [high,piece_empty _ hz,add_zero,mul_zero]
    exact hn
  obtain ⟨hz',hF⟩ := hx hr hz
  refine (mul_le_mul_of_nonneg_left hF ?_).trans ?_
  · simp only [kernel,hr.le,ite_true]
    positivity
  have hxr : x = r • complete z := unsplit hr
  change kernel 2 r * F (complete z) ≤ g x
  rw [hxr]
  exact hg' _ hz' r hr

end Projection
namespace Cone.Six
open Packed AdjacentPair.Shares.Cone.Expr Projection
theorem numerical (h₅ : Five.Win 0x165615535f85 12838226969653068008163745)
    (h₆ : Win 0x109ad9d76685 4475886192171806164305980087) : AdjacentPair.Shares.charge (fourMarks + 1) < 1 - 226/1000000 := by
  refine cost_ratio (billed h₆) ?_ ?_ (Five.part_four h₅)
  · filter_upwards [ae_fresh 4] with z hf
    intro hz
    refine ⟨⟨⟨z,hz,hf,rfl⟩,?_⟩,?_⟩
    · intro i hi
      apply in_walls hz
      rw [← start.1]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    · simp only [Pi.add_apply,goal_eq]
      exact high_le hz
  · norm_num [unit,scale]

end Cone.Six

theorem endpoint_saving : AdjacentPair.Shares.charge (fourMarks + 1) < 1 - 226/1000000 :=
  Cone.Six.numerical Cone.Five.b1356 Cone.Six.b658

end
end AdjacentPair.Shares
#print axioms AdjacentPair.Shares.endpoint_saving
