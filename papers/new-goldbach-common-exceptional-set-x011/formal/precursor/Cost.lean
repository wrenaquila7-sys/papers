import Prices
import Edges

namespace AdjacentPair.Shares.Fixed
open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n : ℕ} {C : ℝ}
def fee (d : ℕ) := 500*margin*cubature d
theorem fee_nonneg (hd : d ≤ 8) : 0 ≤ fee d := by
  have hh : (d:ℝ) ≤ 8 := by exact_mod_cast hd
  have hw : 0 ≤ width d := (width_pos hd).le
  have := margin_pos
  unfold fee cubature
  positivity

def strip (e : Fin n ↪o Fin (d+1)) : Set (Fin d → ℝ) :=
  (domain rough d \ domain (1/9) d) ∪ ⋃ t ∈ (univ : Finset (Finset (Fin n))), face e t

theorem strip_meas (e : Fin n ↪o Fin (d+1)) : MeasurableSet (strip e) :=
  ((measurableSet_domain _ _).diff (measurableSet_domain _ _)).union
    (MeasurableSet.biUnion (Set.to_countable _)
      (fun t _ => face_meas e t))

theorem strip_sub (e : Fin n ↪o Fin (d+1)) : strip e ⊆ domain rough d := by
  rintro z (h|h)
  · exact h.1
  obtain ⟨t,_,ht⟩ := Set.mem_iUnion₂.mp h
  exact ht.1

theorem strip_bound (e : Fin n ↪o Fin (d+1)) (hd : d ≤ 8) (hd' : 0 < d)
    (hn : 1 ≤ n) (hu : n ≤ 4) (h : n < d+1) :
    volume.real (strip e) ≤ (1+2^n) * fee d := by
  unfold strip
  refine (measureReal_union_le ..).trans ((add_le_add (layer_bound hd hd')
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum
      (fun t _ => face_bound e t hd hn hu h)))).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,fee]
  exact le_of_eq (by ring)

def Diff (d : ℕ) (p q : Weight) (R : ℝ) : Prop :=
  ∃ g : (Fin d → ℝ) → ℝ, Integrable g ∧ (∀ z, 0 ≤ g z) ∧ (∫ z, g z) ≤ R * fee d ∧
    ∀ z ∈ domain rough d, |q (d+1) (complete z) -
      (domain (1/9) d).indicator (fun z => p (d+1) (complete z)) z| ≤ g z

theorem Diff.add {p q r s : Weight} {R T : ℝ}
    (hp : Diff d p q R) (hr : Diff d r s T) : Diff d (p+r) (q+s) (R+T) := by
  obtain ⟨g,hg,hg',hg1,hg2⟩ := hp
  obtain ⟨f,hf,hf',hf1,hf2⟩ := hr
  refine ⟨g+f,hg.add hf,fun z => add_nonneg (hg' z) (hf' z),?_,?_⟩
  · rw [integral_add' hg hf,add_mul]
    exact add_le_add hg1 hf1
  intro z hz
  have hh := (abs_add_le ..).trans (add_le_add (hg2 z hz) (hf2 z hz))
  simp only [Pi.add_apply,Set.indicator] at hh ⊢
  split_ifs at * <;> simpa only [add_sub_add_comm,sub_zero] using hh

theorem diff_one (hd : d ≤ 8) (hd' : 0 < d) : Diff d 1 1 1 := by
  let S := domain rough d \ domain (1/9) d
  have hm : MeasurableSet S := (measurableSet_domain _ _).diff (measurableSet_domain _ _)
  have hs : volume S ≠ ⊤ := ((measure_mono (show S ⊆ domain rough d from Set.sdiff_subset)).trans_lt
    (lt_top_iff_ne_top.mpr (volume_domain_ne_top rough_pos.le d))).ne
  refine ⟨S.indicator (fun _ => 1), (integrable_indicator_iff hm).mpr (integrableOn_const hs),
    Set.indicator_nonneg (fun _ _ => zero_le_one),?_,?_⟩
  · rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,one_mul]
    exact layer_bound hd hd'
  intro z hz
  by_cases h : z ∈ domain (1/9) d <;> simp [S,Set.indicator,hz,h,-one_div]

def active (k n : ℕ) : ℝ := if n < k then chooseR k n else 0

theorem diff_lift {f : (Fin n → ℝ) → ℝ} (h : Entry f C)
    (hd : d ≤ 8) (hd' : 0 < d) (hn : 1 ≤ n) (hu : n ≤ 4) :
    Diff d (lift f) (lift (clip f)) (active (d+1) n * (C*(1+2^n))) := by
  have hc := (abs_nonneg _).trans (h.bound 0)
  by_cases hlt : n < d+1
  swap
  · refine ⟨0,integrable_zero _ _ _,fun _ => le_rfl,?_,?_⟩
    · simp only [Pi.zero_apply,integral_zero]
      simp [active,hlt]
    · intro z _
      simp [lift,hlt]
  let g (e : Fin n ↪o Fin (d+1)) := (strip e).indicator (fun _ => C)
  have hg (e) : Integrable (g e) := (integrable_indicator_iff (strip_meas _)).mpr
    (integrableOn_const ((measure_mono (strip_sub e)).trans_lt
      (lt_top_iff_ne_top.mpr (volume_domain_ne_top rough_pos.le _))).ne)
  have hg' (e) : ∀ z, 0 ≤ g e z := Set.indicator_nonneg (fun _ _ => hc)
  refine ⟨fun z => ∑ e, g e z,integrable_finsetSum _ (fun e _ => hg e),
    fun z => sum_nonneg (fun e _ => hg' e z),?_,?_⟩
  · rw [integral_finsetSum _ (fun e _ => hg e)]
    have he (e) : ∫ z, g e z ≤ C*((1+2^n)*fee d) := by
      unfold g
      rw [integral_indicator (strip_meas _),setIntegral_const,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (strip_bound e hd hd' hn hu hlt) hc
    refine (sum_le_sum (fun e _ => he e)).trans ?_
    rw [sum_const,card_univ,Projection.card_embeddings,nsmul_eq_mul,active,ite_eq_left hlt,chooseR]
    exact le_of_eq (by ring)
  intro z hz
  simp only [lift,hlt,ite_true]
  by_cases hx : z ∈ domain (1/9) d
  · rw [Set.indicator_of_mem hx,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro e _
    by_cases hr : complete z ∘ e ∈ region n
    · rw [clip,Set.indicator_of_mem hr,sub_self,abs_zero]
      exact hg' e z
    rw [clip,Set.indicator_of_notMem hr,zero_sub,abs_neg]
    by_cases he : f (complete z ∘ e) = 0
    · rw [he,abs_zero]; exact hg' e z
    obtain ⟨ha,hb⟩ := h.support _ he
    obtain ⟨t,ht⟩ := choose_side hb
    have hs : z ∈ strip e :=
      Or.inr (Set.mem_iUnion₂.mpr ⟨t,mem_univ _,hz,ha,ht,hr⟩)
    unfold g
    rw [Set.indicator_of_mem hs]
    exact h.bound _
  · rw [Set.indicator_of_notMem hx,sub_zero]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro e _
    have hs : z ∈ strip e := Or.inl ⟨hz,hx⟩
    unfold g clip
    rw [Set.indicator_of_mem hs]
    by_cases hr : complete z ∘ e ∈ region n
    · rw [Set.indicator_of_mem hr]; exact h.bound _
    · rw [Set.indicator_of_notMem hr,abs_zero]; exact hc

def rate (d : ℕ) : ℝ :=
  active (d+1) 1 * (1*(1+2^1)) + active (d+1) 2 * (5*(1+2^2)) +
  active (d+1) 3 * (35*(1+2^3)) + active (d+1) 4 * (406*(1+2^4)) + 1

theorem diff_trimmed (hd : d ≤ 8) (hd' : 0 < d) :
    Diff d (fourMarks + 1) (trimmed + 1) (rate d) := by
  rw [four_eq]
  exact ((((diff_lift price_one hd hd' (by decide) (by decide)).add
    (diff_lift price_two hd hd' (by decide) (by decide))).add
    (diff_lift price_three hd hd' (by decide) (by decide))).add
    (diff_lift price_four hd hd' (by decide) (by decide))).add (diff_one hd hd')

end
end AdjacentPair.Shares.Fixed
