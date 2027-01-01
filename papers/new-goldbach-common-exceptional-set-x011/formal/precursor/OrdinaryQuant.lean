import LongQuant
import Total
import Isolated

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   Parameterized versions of OrdClose and the morning audit’s AllFailures. -/

namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares Walk
open scoped Classical Topology
noncomputable section

theorem quantitative {K δ s κ ξ : ℝ} {cs : List Column} (hK : 0 < K) (hT : TwistBound K)
    (hδ : 0 < δ) (hd : δ ≤ 1/9) (hc : ∀ c ∈ cs, admitted δ c)
    (hs₁ : 1/10 < s) (hs : 1/9 - δ/2 ≤ s) (htotal : total s cs < 1)
    (hsk : s < κ) (hk : κ < 1/9) (hξ : 0 < ξ) (hξ' : ξ < 1/9 - κ) :
    ∃ C η γ : ℝ, 0 < C ∧ 0 < η ∧ 0 < γ ∧ Walk.Estimates κ s C η γ ξ := by
  have hδ' : δ ≤ 1 := by linarith
  obtain ⟨C,hC⟩ := coefficient_bound cs
  obtain ⟨κ₀,heq,_,_,hh⟩ := trials_explicit Long.known_trans hδ
  have hs₂ : κ₀ ≤ s := by rw [heq,min_eq_left hd];exact hs
  obtain ⟨σ,hσ,hL⟩ := hh κ ξ (hs₂.trans_lt hsk) hk hξ hξ'
  have hγ : 0 < signedMean s cs := (sub_pos.mpr htotal).trans_le
    (signedMean_lower (by linarith) cs)
  refine ⟨1+8*C,(1-total s cs)/2,signedMean s cs,by linarith [hC.1],by linarith,hγ,?_⟩
  intro ε hε
  have hf := obeys_binned hC.1 hC.2.1 s
  have hrough := normalized_rough (by linarith : s < 1) hf
  have h5 := arithmetic_O5 hs₁.le hK hT hf htotal hε
  have h2 := arithmetic_O2 hK hT hδ hδ' hc hC hs₁ hsk hk (hs.trans_lt hsk)
    hs₂ hσ hξ (by linarith) hL hε
  filter_upwards [hrough,h5,h2] with X hr h₅ h₂
  intro D _ hD
  exact ⟨_,hr,h₂ D hD,h₅⟩

end
end AdjacentPair.Ord

namespace NinthRoot
open Finset Filter
open scoped Classical
open AdjacentPair AdjacentPair.Walk AdjacentPair.Walk.Reflect
open AdjacentPair.Ord (wheel wheel_small wheel_pos quantitative)
open AdjacentPair.Shares.Fixed

theorem fixed_estimates (h : PrimitiveDirichletLZerosOnLine)
    {κ ξ : ℝ} (hsk : rough < κ) (hk : κ < 1/9) (hξ : 0 < ξ) (hξ' : ξ < 1/9-κ) :
    ∃ C η γ : ℝ, 0 < C ∧ 0 < η ∧ 0 < γ ∧ Estimates κ rough C η γ ξ := by
  obtain ⟨_,hK,hT⟩ := prefix_of_grh h
  obtain ⟨cs,hc,ht⟩ := explicit_witness
  exact quantitative hK hT margin_pos (by norm_num [margin]) hc (by linarith [rough_lo])
    le_rfl ht hsk hk hξ hξ'

theorem dyadic_of_estimates {κ s ξ ρ C η γ : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) (hc : 0 < C) (hη : 0 < η) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hp : 0 < ρ) (hp1 : 8*ρ ≤ ξ) (hp2 : 8*ρ ≤ 1)
    (ho : Estimates κ s C η γ ξ) :
    ∀ᶠ X : ℕ in atTop, ((block X).card:ℝ) ≤ (X:ℝ)^(κ+2*ξ+10*ρ) := by
  obtain ⟨N,hN⟩ := choose hp
  let r := min s (min 1 (ρ/(2*degree N)))
  have hd : 0 < degree N := by have := degree_ge N;omega
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r/4 ≤ s := by
    have h : r ≤ s := min_le_left _ _
    linarith
  have hr2 : r/4 < 1 := by
    have h : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr3 : ∀ i ≤ N, 2*r*degree i ≤ ρ := by
    intro i hi
    have h : r ≤ ρ / (2*degree N) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : degree i ≤ degree N := by
      unfold degree
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h' := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle : (degree i:ℝ) ≤ degree N) hr.le
    linarith only [h',(le_div_iff₀ (by positivity)).mp h]
  obtain ⟨n,hn⟩ := reject hκ hc hη hγ hξ hp hp1 hp2 hr hr1 hr2 ho
  obtain ⟨J,hJ⟩ := hN n
  have hall : ∀ᶠ X : ℕ in atTop, ∀ i ∈ Iic N, ∀ j ∈ Iic J,
      ∀ U : Finset ℤ, ∀ hu : U.Nonempty, Labels X (wheel X) (radius X ξ) U →
      Choice hu i j n ((X:ℝ)^κ) ((X:ℝ)^ρ) → False :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j _ => hn i (hr3 i (mem_Iic.mp hi)) j
  filter_upwards [hall,hJ,wheel_small hp,(growth hp).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hbad hv hw hy hx
  by_contra! hm
  obtain ⟨A,ha,hl,hsize⟩ := many_single hx hξ (wheel_pos X) hw hy hm
  obtain ⟨U,hu,hU,i,hi,j,hj,hc'⟩ := hv A ha hl.diam _ hsize
  exact hbad i (mem_Iic.mpr hi) j (mem_Iic.mpr hj) U hU (hl.sub hu) hc'


theorem settings {t : ℝ} (ht : rough < t) :
    ∃ κ ξ ρ : ℝ, rough < κ ∧ κ < 1/9 ∧ 0 < ξ ∧ ξ < 1/9-κ ∧ 0 < ρ ∧
      8*ρ ≤ ξ ∧ 8*ρ ≤ 1 ∧ κ+2*ξ+12*ρ < t := by
  obtain ⟨κ,hk,hk'⟩ := _root_.exists_between (lt_min rough_hi ht)
  obtain ⟨hh,hl⟩ := lt_min_iff.mp hk'
  obtain ⟨ξ,hξ,hξ'⟩ := _root_.exists_between (lt_min (sub_pos.mpr hh) (show (0:ℝ) < (t-κ)/5 by linarith))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hξ'
  refine ⟨κ,ξ,ξ/10,hk,hh,hξ,h1,by positivity,by linarith,?_,by linarith⟩
  linarith [rough_pos]

def Bound (t : ℝ) : Prop :=
  (∀ᶠ X : ℕ in atTop, ((block X).card:ℝ) ≤ (X:ℝ)^t) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ((exceptions N).card:ℝ) ≤ C * (N:ℝ)^t

theorem every_power (h : PrimitiveDirichletLZerosOnLine) {t : ℝ} (ht : rough < t) : Bound t := by
  obtain ⟨κ,ξ,ρ,hk,hk',hξ,hξ',hp,hp1,hp2,hgap⟩ := settings ht
  obtain ⟨C,η,γ,hc,he,hg,ho⟩ := fixed_estimates h hk hk' hξ hξ'
  have hh := dyadic_of_estimates (rough_pos.trans hk) rough_pos hc he hg hξ hp hp1 hp2 ho
  have hb : ∀ᶠ X : ℕ in atTop, ((block X).card:ℝ) ≤ (X:ℝ)^t := by
    filter_upwards [hh,eventually_ge_atTop 1] with X hX hx
    exact hX.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) (by linarith))
  exact ⟨hb,sum_blocks (rough_pos.trans ht) hb⟩

theorem explicit_grh (h : Independent.dirichlet) : Bound (1/9 - 5/10^12) :=
  every_power (fun q _ χ _ => h q χ) (by norm_num [rough,margin])

end NinthRoot
#print axioms NinthRoot.every_power
#print axioms NinthRoot.explicit_grh
