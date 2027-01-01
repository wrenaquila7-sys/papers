import Cost

namespace AdjacentPair.Shares.Fixed
open Finset Filter MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ}
def bill (s : ℝ) (d : ℕ) (p : Weight) (z : Fin d → ℝ) :=
  (domain s d).indicator (fun z => |p (d+1) (complete z)| / ∏ i, complete z i) z

theorem bill_integrable {s : ℝ} (hs : 0 < s) {p : Weight} (hp : Bounded p) (d : ℕ) :
    Integrable (bill s d p) := by
  obtain ⟨h,C,hC⟩ := hp (d+1)
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hi : IntegrableOn (fun _ => C / s^(d+1)) (domain s d) :=
    integrableOn_const (volume_domain_ne_top hs.le d)
  apply (integrable_indicator_iff (measurableSet_domain _ _)).mpr
  refine hi.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · refine (h.comp continuous_complete.measurable).abs.div ?_
    exact Finset.measurable_fun_prod _ fun i _ => ((continuous_apply i).comp continuous_complete).measurable
  filter_upwards [ae_restrict_mem (measurableSet_domain s d)] with z hz
  have hpos := pow_pos hs (d+1)
  rw [Real.norm_eq_abs,abs_div,abs_abs,abs_of_pos (hpos.trans_le (prod_lower hs hz))]
  exact div_le_div₀ hc (hC _) hpos (prod_lower hs hz)

theorem bill_eq (s : ℝ) (d : ℕ) (p : Weight) : (∫ z, bill s d p z) =
    ∫ z in domain s d, |p (d+1) (complete z)| / ∏ i, complete z i :=
  integral_indicator (measurableSet_domain s d)

def denominator (d : ℕ) : ℝ := (111/1000)^d * (1 - d*(111/1000))

theorem den_pos (hd : d ≤ 8) : 0 < denominator d := by
  have h : (d:ℝ) ≤ 8 := by exact_mod_cast hd
  exact mul_pos (by norm_num) (by linarith)

theorem denominator_le {z : Fin d → ℝ} (hz : z ∈ domain rough d) :
    denominator d ≤ ∏ i, complete z i := by
  let a : ℝ := 111/1000
  have ha : 0 < a := by unfold a;norm_num
  let f := fun i => (complete z i - a) / a
  have hf (i) : 0 ≤ f i := div_nonneg (sub_nonneg.mpr (rough_lo.trans (hz.2 i)).le) ha.le
  have hs (s : Finset (Fin (d+1))) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1+f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [sum_insert h,prod_insert h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [hf i]))
      linarith [mul_nonneg (hf i) (sum_nonneg (s := s) (fun j _ => hf j))]
  have he : 1 + ∑ i, f i = (1 - d*a)/a := by
    unfold f
    rw [← Finset.sum_div,sum_sub_distrib,sum_complete,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have he' (i) : a * (1+f i) = complete z i := by unfold f; field_simp;ring
  calc
    _ = a^(d+1) * (1 + ∑ i, f i) := by
      rw [he,pow_succ,mul_assoc,mul_div_cancel₀ _ ha.ne'];rfl
    _ ≤ a^(d+1) * ∏ i, (1+f i) := mul_le_mul_of_nonneg_left (hs _) (by positivity)
    _ = _ := by
      rw [show a^(d+1) = ∏ _i : Fin (d+1), a by simp,← prod_mul_distrib]
      simp_rw [he']

theorem compare (hd8 : d ≤ 8) {p q : Weight} {R : ℝ} (h : Diff d p q R) (hp : Bounded p) (hq : Bounded q) :
    (∫ z, bill rough d q z) ≤ (∫ z, bill (1/9) d p z) + (R*fee d)*(denominator d)⁻¹ := by
  have hden := den_pos hd8
  obtain ⟨g,hg,hg0,hg1,hg2⟩ := h
  have hi := bill_integrable (by norm_num : (0:ℝ) < 1/9) hp d
  have hi' := hg.mul_const ((denominator d)⁻¹)
  refine (integral_mono (bill_integrable rough_pos hq d) (hi.add hi') ?_).trans ?_
  · intro z
    change bill rough d q z ≤ bill (1/9) d p z + g z*(denominator d)⁻¹
    by_cases hz : z ∈ domain rough d
    swap
    · have hz' : z ∉ domain (1/9) d := fun h => hz (mono_domain rough_hi.le _ h)
      simp only [bill,Set.indicator_of_notMem hz,Set.indicator_of_notMem hz',zero_add]
      exact mul_nonneg (hg0 _) (by positivity)
    let D := ∏ i, complete z i
    let b := (domain (1/9) d).indicator (fun z => p (d+1) (complete z)) z
    have hd : denominator d ≤ D := denominator_le hz
    have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
    have hq' : |q (d+1) (complete z)| ≤ |b| + g z := by
      have ht : |q (d+1) (complete z)-b| ≤ g z := hg2 z hz
      linarith [abs_sub_abs_le_abs_sub (q (d+1) (complete z)) b]
    have hb : bill (1/9) d p z = |b| / D := by
      by_cases he : z ∈ domain (1/9) d <;> simp [bill,b,D,he,-one_div]
    rw [hb,bill,Set.indicator_of_mem hz]
    refine (div_le_div_of_nonneg_right hq' hd'.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl ((div_le_div_of_nonneg_left (hg0 z) (by positivity) hd).trans_eq
      (by rw [div_eq_mul_inv]))
  · rw [integral_add' hi hi',integral_mul_const]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hg1 (by positivity))

def loss (d : ℕ) := (rate d * fee d)*(denominator d)⁻¹
set_option maxHeartbeats 1400000 in
theorem numeric_loss : ∑ d ∈ Icc 1 8, loss d < 204/1000000 := by
  rw [show (Icc 1 8 : Finset ℕ) = {1,2,3,4,5,6,7,8} by decide]
  norm_num [loss,rate,active,denominator,fee,cubature,width,margin,chooseR,Nat.choose,Nat.factorial]

theorem trimmed_cost : charge (trimmed+1) < 1 := by
  have h (d : ℕ) (hd : d ∈ Icc 1 8) := compare (mem_Icc.mp hd).2
    (diff_trimmed (mem_Icc.mp hd).2 (mem_Icc.mp hd).1)
    (Projection.realizable_four.1.add (bounded_const 1)) (trimmed_real.1.add (bounded_const 1))
  have hd : domain (1/9) 8 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h' := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (8+1))))
      univ_nonempty (f := fun _ => (1/9 : ℝ)) (g := complete z) (fun i _ => hz.2 i)
    rw [sum_complete] at h'
    norm_num at h'
  have ha : (∑ d ∈ Icc 1 8, ∫ z, bill (1/9) d (fourMarks+1) z) = Shares.charge (fourMarks+1) := by
    rw [show Icc 1 8 = insert 8 (Icc 1 7 : Finset ℕ) by decide,sum_insert (by decide)]
    simp_rw [bill_eq]
    rw [hd,setIntegral_empty,zero_add]
    rfl
  have hb := sum_le_sum h
  rw [sum_add_distrib,ha] at hb
  simp_rw [bill_eq] at hb
  exact hb.trans_lt ((add_lt_add endpoint_saving numeric_loss).trans (by norm_num))

theorem explicit_witness : ∃ cs, (∀ c ∈ cs, admitted margin c) ∧ total rough cs < 1 := by
  obtain ⟨cs,δ,hδ,hc,h⟩ := trimmed_real.2 1 (bounded_const 1) trimmed_cost
  refine ⟨cs,fun c h => admitted_mono (le_add_of_nonneg_right hδ.le) (hc c h),?_⟩
  simpa [charge,total,mass,correction] using h

end
end AdjacentPair.Shares.Fixed
#print axioms AdjacentPair.Shares.Fixed.explicit_witness
