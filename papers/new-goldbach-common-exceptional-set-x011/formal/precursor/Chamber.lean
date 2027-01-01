import Endpoint

/- The ordered simplex has volume at most 1/(d! (d+1)!). Use the
   repository's homogeneous radial integration with weighted gaps. -/
namespace AdjacentPair.Shares.Fixed
open Finset MeasureTheory Cone
open scoped Classical
noncomputable section
variable {d : ℕ}

def gaps (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j =>
    (if j = i then ((d+1-i.val:ℕ):ℝ) else 0) -
    (if j.val+1 = i.val then ((d+1-i.val:ℕ):ℝ) else 0)

theorem gap_det (d : ℕ) : (gaps d).det = (d+1).factorial := by
  have h : (gaps d).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    simp only [gaps,Matrix.of_apply,ite_eq_right (show j ≠ i by omega),
      ite_eq_right (show j.val+1 ≠ i.val by omega),sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp only [gaps,Matrix.of_apply,ite_true,show ∀ i : Fin (d+1), i.val+1 ≠ i.val from
    fun i => by omega,ite_false,sub_zero,← Nat.cast_prod]
  congr 1
  have e := prod_flip (n := d) (fun k => k+1)
  rw [prod_range_add_one_eq_factorial] at e
  rw [← e,← Fin.prod_univ_eq_prod_range (fun j => d-j+1)]
  exact prod_congr rfl fun i _ => by omega

theorem gap_sum (x : Fin (d+1) → ℝ) :
    ∑ i, (gaps d).toLin' x i = ∑ i, x i := by
  simp only [Matrix.toLin'_apply,Matrix.mulVec, dotProduct]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  suffices ∑ i, gaps d i j = 1 by rw [this,one_mul]
  simp only [gaps,Matrix.of_apply,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  induction j using Fin.lastCases with
  | last =>
    rw [sum_eq_zero (fun i _ => ite_eq_right (show (Fin.last d).val+1 ≠ i.val by rw [Fin.val_last]; omega))]
    simp
  | cast j =>
    rw [sum_eq_single j.succ]
    · simp only [Fin.val_castSucc,Fin.val_succ,ite_true]
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show (d+1-j.val:ℕ) = 1 + (d+1-(j.val+1)) by omega)
    · intro i _ h
      exact ite_eq_right (by simp only [Fin.val_castSucc]; intro he; apply h; apply Fin.ext; simp only [Fin.val_succ]; omega)
    · simp

theorem gap_pos {x : Fin (d+1) → ℝ} (hx : StrictMono x) (hp : ∀ i, 0 < x i) :
    ∀ i, 0 ≤ (gaps d).toLin' x i := by
  intro i
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,gaps,Matrix.of_apply,sub_mul,
    ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  induction i using Fin.cases with
  | zero =>
    rw [sum_eq_zero (fun j _ => ite_eq_right (show j.val+1 ≠ (0 : Fin (d+1)).val by simp)),sub_zero]
    exact mul_nonneg (by positivity) (hp _).le
  | succ i =>
    rw [sum_eq_single i.castSucc]
    · simp only [Fin.val_castSucc,Fin.val_succ,ite_true]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hx (show i.castSucc < i.succ by simp)).le
        (by positivity))
    · intro j _ h
      exact ite_eq_right (by simp only [Fin.val_succ]; intro he; apply h; apply Fin.ext; simp only [Fin.val_castSucc]; omega)
    · simp

theorem chamber_vol (hd : 0 < d) : volume.real (domain 0 d) ≤
    1 / (d.factorial * ((d+1).factorial:ℝ)) := by
  let f := (domain 0 d).indicator (fun _ => (1:ℝ))
  let g := monomial (fun _ : Fin (d+1) => 0)
  let A := (gaps d).toLin'
  have ha : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hm : Measure.map A volume =
      ENNReal.ofReal (((d+1).factorial:ℝ)⁻¹) • volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi
      (show (gaps d).det ≠ 0 by rw [gap_det];positivity),gap_det,abs_of_pos (by positivity)]
  have hg : Integrable g (Measure.map A volume) := by
    rw [hm]
    exact (integrable_monomial _).smul_measure ENNReal.ofReal_ne_top
  have hg' := (integrable_map_measure hg.aestronglyMeasurable ha.aemeasurable).mp hg
  have h := radial_bound 0 (f := f) (measurable_const.indicator (measurableSet_domain _ _))
    (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z) hg'
  have h' : ∀ᵐ x, ray 0 f (split x) ≤ (g ∘ A) x := by
    filter_upwards with x
    let r := ∑ i, x i
    let z : Fin d → ℝ := r⁻¹ • (fun i : Fin d => x i.castSucc)
    have hpos : 0 ≤ (g ∘ A) x := by
      simp only [Function.comp_apply,g,monomial]
      apply prod_nonneg
      intro i _
      unfold kernel
      split <;> positivity
    change kernel 0 r * f z ≤ _
    by_cases hz : z ∈ domain 0 d
    swap
    · simpa only [f,Set.indicator_of_notMem hz,mul_zero] using hpos
    rw [show f z = 1 by exact Set.indicator_of_mem hz _,mul_one]
    by_cases hr : 0 ≤ r
    swap
    · simpa [kernel,hr] using hpos
    have hr' : 0 < r := by
      rcases hr.eq_or_lt with he|he
      · have hb := hz.2 (Fin.castSucc (⟨0,hd⟩ : Fin d))
        rw [complete,Fin.snoc_castSucc] at hb
        simp [z,← he] at hb
      exact he
    have hx : x = r • complete z := by
      have hu : ∑ i : Fin d, z i = r⁻¹ * ∑ i : Fin d, x i.castSucc := by
        simp [z,mul_sum]
      funext i
      induction i using Fin.lastCases with
      | cast i => simp [complete,z,hr'.ne']
      | last =>
        simp only [Pi.smul_apply,smul_eq_mul,complete,Fin.snoc_last,hu,mul_sub,
          mul_one,mul_inv_cancel_left₀ hr'.ne']
        unfold r
        rw [Fin.sum_univ_castSucc]; ring
    have hxm : StrictMono x := by
      intro i j hij
      rw [hx]
      exact mul_lt_mul_of_pos_left (hz.1 hij) hr'
    have hxp : ∀ i, 0 < x i := by
      intro i
      rw [hx]
      exact mul_pos hr' (hz.2 i)
    change kernel 0 r ≤ monomial _ ((gaps d).toLin' x)
    rw [monomial_eval _ (gap_pos hxm hxp),gap_sum]
    simp [kernel,hr,r]
  specialize h h'
  change _ ≤ ∫ x, g (A x) at h
  rw [← integral_map ha.aemeasurable hg.aestronglyMeasurable,hm,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,show (∫ x, g x) = 1 by
      simp [g,integral_monomial],mul_one,Nat.add_zero] at h
  unfold f at h
  rw [integral_indicator (measurableSet_domain _ _),setIntegral_const,smul_eq_mul,mul_one] at h
  rw [one_div,mul_inv_rev,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact h

end
end AdjacentPair.Shares.Fixed
