import Windows
import OrdinaryQuant

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   BatchWalkLabels and AllFailures with one fixed grid and low rather than zero counts. -/

namespace AdjacentPair.Walk
open Finset Filter
open scoped Classical
noncomputable section
def Scarce (c : ℝ) (a l u : ℤ) (X W R : ℕ) (U : Finset ℤ) : Prop :=
  (∀ h ∈ U, (X:ℤ) ≤ h ∧ h < 2*X ∧ Even h ∧ few X W c h a l u) ∧
  (∀ h ∈ U, ∀ k ∈ U, |h-k| ≤ R ∧ (W:ℤ) ∣ h-k)

variable {c : ℝ} {a l u : ℤ} {X W R : ℕ} {U A : Finset ℤ} {Y K ρ ξ κ : ℝ}

theorem Scarce.sub (h : Scarce c a l u X W R U) (ha : A ⊆ U) : Scarce c a l u X W R A :=
  ⟨fun _ hx => h.1 _ (ha hx),fun _ hx _ hy => h.2 _ (ha hx) _ (ha hy)⟩

theorem Scarce.diam (h : Scarce c a l u X W R U) : Family.Diameter U X := by
  intro x hx y hy
  obtain ⟨ha,hb,_⟩ := h.1 x hx
  obtain ⟨hc,hd,_⟩ := h.1 y hy
  rw [abs_le]
  omega

open Real AdjacentPair.Ord Selberg Reflect
variable {r s C γ η ε : ℝ}
theorem reject_few (hκ : 0 < κ) (hc : 0 < C) (he : 0 < η) (hg : 0 < γ) (hξ : 0 < ξ)
    (hρ : 0 < ρ) (hρ' : 8*ρ ≤ ξ) (hρ'' : 8*ρ ≤ 1)
    (hr : 0 < r) (hrs : r/4 ≤ s) (hr' : r/4 < 1)
    (ho : Estimates κ s C η γ ξ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ i : ℕ, 2*r*degree i ≤ ρ → ∀ j : ℕ,
      ∀ᶠ X : ℕ in atTop, ∀ a l u : ℤ, ∀ U : Finset ℤ, ∀ hu : U.Nonempty,
        Scarce c a l u X (wheel X) (radius X ξ) U →
        Choice hu i j n ((X:ℝ)^κ) ((X:ℝ)^ρ) → False := by
  obtain ⟨c,hc0,n,hn⟩ := pairs_gate (normCost_two hc hr hg) hg he
  refine ⟨c,hc0,n,fun i hi j => ?_⟩
  obtain ⟨H,δ,hH,hδ,barrier⟩ := hn j
  obtain ⟨ε,hε,hε1,accuracy⟩ := obtain_accuracy i j n hH hδ
  filter_upwards [ho ε hε,crop_wheel hξ,radius_crop hξ i,radius_crop hξ j,
    (growth hρ).eventually_ge_atTop 20,(growth hρ).eventually_ge_atTop (1/(ε/2)),
    wheel_small hρ,mass_bound hr,premium_small (degree i) (half_pos hε),prime_short hr',
    log_short hρ hc γ,eventually_ge_atTop 100] with
    X ho' hwc hri hrj hy he' hw' hm hp hshort hl hx a l u U hu hU ch
  let W := wheel X
  let Y := (X:ℝ)^ρ
  let R := radius X ξ
  let D := crop X ξ
  let K := (X:ℝ)^κ
  let L := C * log X + γ
  have hx1 : 1 ≤ X := by omega
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx1
  have hy1 : 1 ≤ Y := le_trans (by norm_num) hy
  have hyX : Y^8 ≤ X := by
    unfold Y
    rw [← Real.rpow_mul_natCast (by positivity)]
    refine (Real.rpow_le_rpow_of_exponent_le hx' (z := 1) ?_).trans_eq (Real.rpow_one _)
    push_cast
    linarith only [hρ'']
  have hd := crop_small hx1 hρ'
  obtain ⟨hw10,hd8⟩ := basic_bounds hy hw' hyX hd
  let h := U.max' hu
  have hh : h ∈ U := max'_mem U hu
  obtain ⟨ha,hb,_,hv0⟩ := hU.1 h hh
  have hh' : |h| ≤ 2*X := abs_le.mpr ⟨by omega,hb.le⟩
  have hw : 0 < W := wheel_pos X
  have w := hv0.1
  have hi' := w.ne hw hw10
  have hε2 : 1/Y ≤ ε/2 := (div_le_iff₀ (by positivity : 0 < Y)).mpr
    ((div_le_iff₀' (by positivity : 0 < ε/2)).mp he')
  have hK : 1 ≤ K := Real.one_le_rpow hx' hκ.le
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hc.le (log_natCast_nonneg _)) hg.le
  have hcap := major_short r hi hx1
  have hs := make_sieve (i := i) (R := (R:ℤ)) w hw hw10 hh' hy hw' hyX hε2 hm.1
    hcap (hp r) (hri.trans (by omega))
  obtain ⟨V,hv,h2,h5⟩ := ho' D hwc (crop_pow X ξ)
  have hd' := make_data (R := (R:ℤ)) (j := j) w hw hw10 hc hr hg hm.1
    (Real.rpow_le_rpow_of_exponent_le hx' hrs) hshort (zero_lt_one.trans_le hK)
    (hm.2 W hw) hv h2 h5 hrj hd8
  have thin (k : ℕ) (ht : 2^(k+1)*(R:ℤ) ≤ (D:ℤ)) :
      Thin (domain W h a l u) h (2^(k+1)*R) W (1/Y^4) := by
    apply w.thin hw hw10 hy hw' (by positivity)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (((2:ℤ)^(k+1)*(R:ℤ):ℤ):ℝ) ≤ D)
      (by positivity)).trans hd
  let A := (Family.level hu i).law
  let B := (Family.level hu j).law
  have q : Reflect.Budget hu i j n Y (1/Y^4) L (majorCap X r) K A.peak B.peak :=
    ⟨hy1,rfl,hK,ch.many,hs.cap,hcap,hL,hl,A.peak_pos.le,ch.coarse,Family.level_cap hu j,
      B.peak_pos.le,ch.fine⟩
  have hz : ∀ a ∈ U, a ≠ 0 := by
    intro x h
    have hv' := (hU.1 x h).1
    omega
  apply barrier hi' hu hh hz hU.2 A.le_peak B.le_peak hε.le hε1
    (by positivity) (zero_lt_one.trans_le hK) hL (thin i hri) (thin j hrj)
    hs hd' _ (accuracy q (hε2.trans (by linarith)))
  exact mean_paid hw hw10 hc0 w hu (fun m hm => le_max' _ m hm)
    (fun m hm => (hU.1 m hm).2.2.2)

def localBad (X W : ℕ) (c : ℝ) (a l u : ℤ) := (Ico X (2*X)).filter fun (m : ℕ) =>
  Even m ∧ few X W c m a l u

theorem pick_few (hw : 0 < W) (hK : 0 < K)
    (hh : (boxes X W R).card * K < ((localBad X W c a l u).card:ℝ)) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Scarce c a l u X W R U ∧ K ≤ U.card := by
  have maps : ∀ x ∈ localBad X W c a l u, color W R x ∈ boxes X W R := by
    intro x hx
    have hu := (mem_Ico.mp (mem_filter.mp hx).1).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hu.le))⟩
  obtain ⟨col,_,hc⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    maps (b := K) (by rwa [nsmul_eq_mul])
  let V := (localBad X W c a l u).filter fun x => color W R x = col
  let U := V.image (fun x : ℕ => (x:ℤ))
  have he : U.card = V.card := card_image_of_injective _ Int.ofNat_injective
  have hk : K ≤ U.card := by rw [he]; exact hc.le
  refine ⟨U,card_pos.mp (by exact_mod_cast hK.trans_le hk),?_,hk⟩
  constructor
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,heven,hbad⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact ⟨by omega,by omega,by exact_mod_cast heven,by simpa using hbad⟩
  intro x hx y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact color_near ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

theorem many_few (hx : 1 ≤ X) (hξ : 0 < ξ) (hw : 0 < W)
    (hw' : (W:ℝ) ≤ (X:ℝ)^ρ) (hy : 20 ≤ (X:ℝ)^ρ)
    (hm : (X:ℝ)^(κ + 2*ξ + 10*ρ) < (localBad X W c a l u).card) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Scarce c a l u X W (radius X ξ) U ∧
      (X:ℝ)^κ * ((X:ℝ)^ρ)^8 ≤ U.card := by
  have hpos : 0 < (X:ℝ) := by positivity
  apply pick_few hw (by positivity)
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
    (box_count hx hξ hw' hy) (by positivity)).trans ?_) hm
  rw [show (X:ℝ)^(2*ξ)*((X:ℝ)^ρ)^2 * ((X:ℝ)^κ*((X:ℝ)^ρ)^8) =
    ((X:ℝ)^κ*(X:ℝ)^(2*ξ))*((X:ℝ)^ρ)^10 by ring,
    ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  push_cast
  exact le_of_eq (by ring_nf)


end
end AdjacentPair.Walk

namespace NinthRoot
open Finset Filter
open scoped Classical
open AdjacentPair AdjacentPair.Walk AdjacentPair.Walk.Reflect
open AdjacentPair.Ord (wheel wheel_small wheel_pos)
theorem localized {κ s ξ ρ C η γ : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) (hc : 0 < C) (hη : 0 < η) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hp : 0 < ρ) (hp1 : 8*ρ ≤ ξ) (hp2 : 8*ρ ≤ 1)
    (ho : Estimates κ s C η γ ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ a l u : ℤ, ((localBad X (wheel X) c a l u).card:ℝ) ≤ (X:ℝ)^(κ+2*ξ+10*ρ) := by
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
  obtain ⟨c,hc0,n,hn⟩ := reject_few hκ hc hη hγ hξ hp hp1 hp2 hr hr1 hr2 ho
  obtain ⟨J,hJ⟩ := hN n
  have hall : ∀ᶠ X : ℕ in atTop, ∀ i ∈ Iic N, ∀ j ∈ Iic J,
      ∀ a l u : ℤ, ∀ U : Finset ℤ, ∀ hu : U.Nonempty, Scarce c a l u X (wheel X) (radius X ξ) U →
      Choice hu i j n ((X:ℝ)^κ) ((X:ℝ)^ρ) → False :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j _ => hn i (hr3 i (mem_Iic.mp hi)) j
  refine ⟨c,hc0,?_⟩
  filter_upwards [hall,hJ,wheel_small hp,(growth hp).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hbad hv hw hy hx a l u
  by_contra! hm
  obtain ⟨A,ha,hl,hsize⟩ := many_few hx hξ (wheel_pos X) hw hy hm
  obtain ⟨U,hu,hU,i,hi,j,hj,hc'⟩ := hv A ha hl.diam _ hsize
  exact hbad i (mem_Iic.mpr hi) j (mem_Iic.mpr hj) a l u U hU (hl.sub hu) hc'



end NinthRoot
#print axioms NinthRoot.localized
