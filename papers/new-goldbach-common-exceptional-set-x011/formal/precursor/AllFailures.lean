import Global
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkLabels

/- Adapted from BatchWalkLabels.lean at CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3, Apache-2.0.
   Changes use a single failure, retain a strict exponent and count up to N. -/
open Finset Filter
open scoped Classical
namespace NinthRoot
open AdjacentPair AdjacentPair.Ord AdjacentPair.Walk AdjacentPair.Walk.Reflect
variable {X W R : ℕ} {K ξ κ ρ : ℝ}

theorem pick_single (hw : 0 < W) (hK : 0 < K)
    (hh : (boxes X W R).card * K < ((block X).card:ℝ)) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Labels X W R U ∧ K ≤ U.card := by
  have maps : ∀ x ∈ block X, color W R x ∈ boxes X W R := by
    intro x hx
    have hu := (mem_Ico.mp (mem_filter.mp hx).1).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hu.le))⟩
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    maps (b := K) (by rwa [nsmul_eq_mul])
  let V := (block X).filter fun x => color W R x = c
  let U := V.image (fun x : ℕ => (x:ℤ))
  have he : U.card = V.card := card_image_of_injective _ Int.ofNat_injective
  have hk : K ≤ U.card := by rw [he]; exact hc.le
  refine ⟨U,card_pos.mp (by exact_mod_cast hK.trans_le hk),?_,hk⟩
  constructor
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,heven,hbad⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact ⟨by omega,by omega,by exact_mod_cast heven,by simpa⟩
  intro x hx y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact color_near ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

theorem many_single (hx : 1 ≤ X) (hξ : 0 < ξ) (hw : 0 < W)
    (hw' : (W:ℝ) ≤ (X:ℝ)^ρ) (hy : 20 ≤ (X:ℝ)^ρ)
    (hm : (X:ℝ)^(κ + 2*ξ + 10*ρ) < (block X).card) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Labels X W (radius X ξ) U ∧
      (X:ℝ)^κ * ((X:ℝ)^ρ)^8 ≤ U.card := by
  have hpos : 0 < (X:ℝ) := by positivity
  apply pick_single hw (by positivity)
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
    (box_count hx hξ hw' hy) (by positivity)).trans ?_) hm
  rw [show (X:ℝ)^(2*ξ)*((X:ℝ)^ρ)^2 * ((X:ℝ)^κ*((X:ℝ)^ρ)^8) =
    ((X:ℝ)^κ*(X:ℝ)^(2*ξ))*((X:ℝ)^ρ)^10 by ring,
    ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  push_cast
  exact le_of_eq (by ring_nf)

def Result : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1/9 ∧
    (∀ᶠ X : ℕ in atTop, ((block X).card:ℝ) ≤ (X:ℝ)^t) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ((exceptions N).card:ℝ) ≤ C * (N:ℝ)^t

theorem from_ordinary (h : Ordinary wheel) : Result := by
  obtain ⟨κ,s,C,η,γ,ξ,hκ,_,hs,hc,hη,hγ,hξ,hgap,ho⟩ := h
  let ρ := min (ξ/8) (min (1/8) ((1/9-(κ+2*ξ))/20))
  have hp : 0 < ρ := by
    have h0 := sub_pos.mpr hgap
    unfold ρ
    positivity
  have hp1 : 8*ρ ≤ ξ := by
    have h : ρ ≤ ξ/8 := min_le_left _ _
    linarith
  have hp2 : 8*ρ ≤ 1 := by
    have h : ρ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hp3 : κ+2*ξ+10*ρ < 1/9 := by
    have h : ρ ≤ (1/9-(κ+2*ξ))/20 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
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
  have ht : 0 < κ+2*ξ+10*ρ := by positivity
  suffices hb : ∀ᶠ X : ℕ in atTop, ((block X).card:ℝ) ≤ (X:ℝ)^(κ+2*ξ+10*ρ) from
    ⟨_,ht,hp3,hb,sum_blocks ht hb⟩
  filter_upwards [hall,hJ,wheel_small hp,(growth hp).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hbad hv hw hy hx
  by_contra! hm
  obtain ⟨A,ha,hl,hsize⟩ := many_single hx hξ (wheel_pos X) hw hy hm
  obtain ⟨U,hu,hU,i,hi,j,hj,hc'⟩ := hv A ha hl.diam _ hsize
  exact hbad i (mem_Iic.mpr hi) j (mem_Iic.mpr hj) U hU (hl.sub hu) hc'

end NinthRoot

#print axioms AdjacentPair.Walk.choose
#print axioms AdjacentPair.Walk.reject
#print axioms AdjacentPair.Walk.transfer
#print axioms NinthRoot.from_ordinary
