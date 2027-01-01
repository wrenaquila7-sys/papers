import Chamber
import Approx
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesRecurrence

/- Quantitative boundary estimates. A translate through a marked tuple
   increases all of its coordinates at unit speed and compensates at
   a single unmarked coordinate. It traverses each boundary layer at
   most twice. -/
namespace AdjacentPair.Shares.Fixed
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
variable {n d : ℕ}

theorem margin_pos : 0 < margin := by norm_num [margin]
theorem rough_lo : 111/1000 < rough := by norm_num [rough,margin]
theorem rough_pos : 0 < rough := by linarith [rough_lo]
theorem rough_hi : rough < 1/9 := by unfold rough; linarith [margin_pos]

def width (d : ℕ) : ℝ := 1 + 24/1000 - 103/1000*(d+1) + 5/1000*d*(d+1)

theorem width_pos (hd : d ≤ 8) : 0 < width d := by
  have h : (d:ℝ) ≤ 8 := by exact_mod_cast hd
  unfold width
  nlinarith

def cubature (d : ℕ) : ℝ := width d ^ d / (d.factorial * ((d+1).factorial:ℝ))

def ramp (j : Fin d) : ℝ := -103/1000 + 10/1000*j.val
def offset (v : Fin d → ℝ) (j : Fin d) : ℝ := 2/1000*v j + ramp j
def hull (v : Fin d → ℝ) : Set (Fin d → ℝ) :=
  (fun z => (width d)⁻¹ • (z + offset v)) ⁻¹' domain 0 d

theorem hull_meas (v : Fin d → ℝ) : MeasurableSet (hull v) :=
  (measurableSet_domain _ _).preimage (by fun_prop)

theorem hull_eq (v : Fin d → ℝ) (hd : d ≤ 8) :
    volume (hull v) = ENNReal.ofReal (width d ^ d) * volume (domain 0 d) := by
  change volume ((fun z => z + offset v) ⁻¹'
    ((fun z => (width d)⁻¹ • z) ⁻¹' domain 0 d)) = _
  rw [measure_preimage_add_right,Measure.addHaar_preimage_smul volume
    (inv_ne_zero (width_pos hd).ne'),inv_pow,inv_inv,abs_of_pos (pow_pos (width_pos hd) _)]
  simp

theorem hull_vol (v : Fin d → ℝ) (hd : d ≤ 8) (hd' : 0 < d) :
    volume.real (hull v) ≤ cubature d := by
  change (volume (hull v)).toReal ≤ _
  rw [hull_eq v hd,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos (width_pos hd) _).le]
  exact (mul_le_mul_of_nonneg_left (chamber_vol hd') (pow_pos (width_pos hd) _).le).trans_eq
    (by rw [mul_one_div];rfl)

theorem sum_ramp (d : ℕ) :
    ∑ j : Fin d, ramp j = -103/1000*d + 5/1000*((d:ℝ)-1)*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    change ∑ j : Fin d, ramp j + _ = _
    rw [ih,ramp,Fin.val_last]
    push_cast
    ring

def stepVec (v : Fin d → ℝ) (i : ℕ) : Fin d → ℝ := ((i:ℝ)*margin) • v
def advance (v z : Fin d → ℝ) (i : ℕ) := z + stepVec v i

def thinSet (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  ∀ z, ∀ i j k : ℕ, i < j → j < k →
    advance v z i ∈ S → advance v z j ∈ S → advance v z k ∈ S → False

def samples : ℕ := 360000000
theorem samples_eq : (samples:ℝ)*margin = 4/1000 := by norm_num [samples,margin]

theorem tube_bound {S : Set (Fin d → ℝ)} (hd : d ≤ 8) (hd' : 0 < d)
    (hm : MeasurableSet S) (hs : S ⊆ domain rough d)
    {v : Fin d → ℝ} (hv : ∀ j, -4 ≤ v j ∧ v j ≤ 1) (hsum : |∑ j, v j| ≤ 8) (ht : thinSet S v) :
    volume.real S ≤ 500*margin*cubature d := by
  let T (i : ℕ) := (fun z => z + stepVec v i) ⁻¹' S
  have hT (i) : MeasurableSet (T i) := hm.preimage (by fun_prop)
  have hsub (i) (hi : i ∈ range samples) : T i ⊆ hull v := by
    have hi' : (i:ℝ)*margin ≤ 4/1000 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) margin_pos.le).trans_eq samples_eq
    intro z hz
    let y := z + stepVec v i
    let w := z + offset v
    let r := 2/1000-(i:ℝ)*margin
    have hab : |r| ≤ 2/1000 := by
      unfold r
      rw [abs_le]
      constructor <;> linarith [mul_nonneg (Nat.cast_nonneg i (α := ℝ)) margin_pos.le]
    have he (j) : w j = y j + r*v j + ramp j := by
      simp only [w,y,r,Pi.add_apply,stepVec,Pi.smul_apply,smul_eq_mul,offset];ring
    have dev (j) : |r*v j| ≤ 8/1000 := by
      rw [abs_mul]
      have h : |v j| ≤ 4 := abs_le.mpr ⟨(hv j).1,by linarith [(hv j).2]⟩
      exact (mul_le_mul hab h (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hy : y ∈ domain rough d := hs hz
    have pos (j : Fin d) : 0 < w j := by
      have h : 111/1000 < y j := by
        simpa [complete] using rough_lo.trans (hy.2 j.castSucc)
      rw [he,ramp]
      linarith [(abs_le.mp (dev j)).1,Nat.cast_nonneg (α := ℝ) j.val]
    have mono : StrictMono w := by
      intro a b hab'
      have h : y a < y b := by
        simpa only [complete,Fin.snoc_castSucc] using hy.1 (Fin.castSucc_lt_castSucc_iff.mpr hab')
      have h' : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val by omega)
      have h'' : |r*(v a - v b)| ≤ 10/1000 := by
        rw [abs_mul]
        have hh : |v a - v b| ≤ 5 := by
          rw [abs_le]
          constructor <;> linarith [(hv a).1,(hv a).2,(hv b).1,(hv b).2]
        exact (mul_le_mul hab hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
      rw [he,he,ramp,ramp]
      linarith [(abs_le.mp h'').2]
    have upper (j : Fin d) : w j + ∑ b, w b < width d := by
      have hl : y j < 1-∑ b, y b := by
        simpa only [complete,Fin.snoc_castSucc,Fin.snoc_last] using hy.1 (Fin.castSucc_lt_last j)
      have hds : |r * ∑ b, v b| ≤ 16/1000 := by
        rw [abs_mul]
        exact (mul_le_mul hab hsum (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hle : (j.val:ℝ) ≤ d := by exact_mod_cast j.isLt.le
      simp_rw [he,sum_add_distrib,← mul_sum,sum_ramp]
      unfold width ramp
      linarith [(abs_le.mp hds).2,(abs_le.mp (dev j)).2]
    let u := (width d)⁻¹ • w
    have hwidth := width_pos hd
    have hm' : StrictMono (complete u) := by
      intro a b h
      induction b using Fin.lastCases with
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) h)
        | cast a =>
          simp only [complete,Fin.snoc_castSucc,u,Pi.smul_apply,smul_eq_mul]
          exact mul_lt_mul_of_pos_left (mono (Fin.castSucc_lt_castSucc_iff.mp h)) (by positivity)
      | last =>
        induction a using Fin.lastCases with
        | last => omega
        | cast a =>
          simp only [complete,Fin.snoc_castSucc,Fin.snoc_last,u,Pi.smul_apply,smul_eq_mul,← mul_sum]
          rw [lt_sub_iff_add_lt,← mul_add,inv_mul_lt_iff₀ hwidth,mul_one]
          exact upper a
    refine ⟨hm',fun j => ?_⟩
    let a : Fin d := ⟨0,hd'⟩
    have hp : 0 < complete u a.castSucc := by
      simp only [complete,Fin.snoc_castSucc,u,Pi.smul_apply,smul_eq_mul]
      exact mul_pos (by positivity) (pos a)
    exact hp.trans_le (hm'.monotone (by unfold a; simp))
  have hfin := (measure_mono hs).trans_lt (lt_top_iff_ne_top.mpr (volume_domain_ne_top rough_pos.le d))
  have he (i) : volume (T i) = volume S := measure_preimage_add_right _ _ _
  let f (i : ℕ) := (T i).indicator (fun _ => (1:ℝ))
  have hf (i) : Integrable (f i) := (integrable_indicator_iff (hT i)).mpr
    (integrableOn_const (by rw [he]; exact hfin.ne))
  have hint (i) : ∫ z, f i z = volume.real S := by
    unfold f
    rw [integral_indicator (hT i),setIntegral_const,smul_eq_mul,mul_one,Measure.real,he]
    rfl
  have bound (z : Fin d → ℝ) :
      (∑ i ∈ range samples, f i z) ≤ (hull v).indicator (fun _ => (2:ℝ)) z := by
    by_cases hz : z ∈ hull v
    swap
    · rw [Set.indicator_of_notMem hz]
      exact sum_nonpos fun i hi => le_of_eq (Set.indicator_of_notMem
        (show z ∉ T i from fun h => hz (hsub i hi h)) _)
    rw [Set.indicator_of_mem hz]
    let B := (range samples).filter fun i => z ∈ T i
    have hcard : B.card ≤ 2 := by
      by_cases h : B.Nonempty
      swap
      · simp [not_nonempty_iff_eq_empty.mp h]
      let l := B.min' h
      let r := B.max' h
      have hb : B ⊆ {l,r} := by
        intro j hj
        by_contra hne
        simp only [mem_insert,mem_singleton,not_or] at hne
        exact ht z l j r (lt_of_le_of_ne (min'_le B j hj) (Ne.symm hne.1))
          (lt_of_le_of_ne (le_max' B j hj) hne.2) (mem_filter.mp (min'_mem B h)).2
          (mem_filter.mp hj).2 (mem_filter.mp (max'_mem B h)).2
      exact (card_le_card hb).trans (card_le_two)
    simp only [f,Set.indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hcard
  have hfin' : volume (hull v) ≠ ⊤ := by
    rw [hull_eq v hd]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_domain_ne_top (by norm_num) _)
  have hm' := integral_mono (integrable_finsetSum _ (fun i _ => hf i))
    ((integrableOn_const hfin').integrable_indicator
      (show MeasurableSet (hull v) from hull_meas v)) bound
  change (∫ z, ∑ i ∈ range samples, f i z) ≤ ∫ z, (hull v).indicator (fun _ => (2:ℝ)) z at hm'
  rw [integral_finsetSum _ (fun i _ => hf i),integral_indicator (show MeasurableSet (hull v) from hull_meas v),
    setIntegral_const,smul_eq_mul] at hm'
  simp only [hint,sum_const,card_range,nsmul_eq_mul] at hm'
  have heq : (samples:ℝ)*(500*margin*cubature d) = cubature d*2 := by
    linear_combination 500*cubature d * samples_eq
  exact le_of_mul_le_mul_left (hm'.trans ((mul_le_mul_of_nonneg_right (hull_vol v hd hd') (by norm_num)).trans_eq heq.symm)) (by norm_num [samples])

end
end AdjacentPair.Shares.Fixed
