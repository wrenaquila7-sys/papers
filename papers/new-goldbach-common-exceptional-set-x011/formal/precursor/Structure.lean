import Peak

/- Hereditary control of iterated difference sets of binary failures.
   The sieve parameter order follows BatchWalkLabels in the pinned source. -/
namespace NinthRoot
open Finset Filter
open scoped Classical Pointwise
open AdjacentPair AdjacentPair.Walk AdjacentPair.Walk.Reflect
open AdjacentPair.Ord (wheel wheel_small wheel_pos)
open AdjacentPair.Shares.Fixed
open AdjacentPair.Walk.Family (level double_support)
noncomputable section

variable {A U : Finset ℤ} {j i n k X W R : ℕ} {K Y : ℝ}
theorem diff_inside (hu : U.Nonempty) {x y : ℤ} (hx : x ∈ U) (hy : y ∈ U) (j : ℕ) :
    x-y ∈ (level hu j).law.support := by
  induction j with
  | zero =>
    rw [level]
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  | succ j ih =>
    rw [level]
    exact (double_support _ _).mpr ⟨_,ih,_,diff_inside_zero j,by ring⟩
where
  diff_inside_zero (j : ℕ) : y-y ∈ (level hu j).law.support := by
    induction j with
    | zero =>
      rw [level]
      exact mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,rfl⟩
    | succ j ih =>
      rw [level]
      exact (double_support _ _).mpr ⟨_,ih,_,ih,by ring⟩

theorem small_differences (hu : U.Nonempty) (hY : 1 ≤ Y) (hK : 0 < K)
    {L : ℝ} (ch : Choice hu i j (n+k+k+1) L Y)
    (hp : 1 < K * Y^6 * (level hu j).law.peak) :
    (((k • U) - (k • U)).card:ℝ) ≤ K * Y^8 := by
  let G := (level hu j).law.support
  let B := (level hu j).law.peak
  let D : ℝ := (level hu (j+1)).law.support.card
  have hg : G.Nonempty := (level hu j).law.support_nonempty
  have hg' : 0 < (G.card:ℝ) := by exact_mod_cast hg.card_pos
  have hb : 0 < B := (level hu j).law.peak_pos
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have hgb : 1 ≤ G.card * B := (level hu j).law.card_peak
  obtain ⟨a,ha⟩ := id hu
  have hsub : ((G+U).card:ℝ) ≤ D := by
    refine Nat.cast_le.mpr (card_le_card_of_injOn (· - a) ?_ (fun _ _ _ _ h => sub_left_injective h))
    intro x hx
    obtain ⟨g,hg',u,hu',rfl⟩ := mem_add.mp hx
    exact (double_support _ _).mpr ⟨_,hg',_,diff_inside hu hu' ha j,by ring⟩
  have hdg : (G.card:ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_le_card_add_right hu)).trans hsub
  have hd' : B * D ≤ Y := by simpa using ch.fine 1 (by omega)
  have hds : D ≤ K * Y^7 := by
    calc
      D ≤ K * Y^6 * B * D := le_mul_of_one_le_left hd hp.le
      _ = K * Y^6 * (B * D) := by ring
      _ ≤ K * Y^6 * Y := mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = _ := by ring
  have hh : ((G+U).card:ℝ) / G.card ≤ B * D := by
    rw [div_le_iff₀ hg']
    exact hsub.trans ((le_mul_of_one_le_right hd hgb).trans_eq (by ring))
  have h1 : (((k • U) - (k • U)).card:ℝ) ≤
      (((G+U).card:ℝ) / G.card)^(k+k) * G.card := by
    simpa using (NNRat.cast_le (K := ℝ)).mpr
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hg U k k)
  exact h1.trans ((mul_le_mul
    ((pow_le_pow_left₀ (by positivity) hh (k+k)).trans (ch.fine _ (by omega)))
    (hdg.trans hds) hg'.le (by linarith)).trans_eq (by ring))

def failures (X : ℕ) (A : Finset ℤ) : Prop :=
  ∀ h ∈ A, (X:ℤ) ≤ h ∧ h < 2*X ∧ Even h ∧ bad h.toNat

theorem color_slice (ha : A.Nonempty) (hh : failures X A) (hw : 0 < W) (R : ℕ) :
    ∃ V ⊆ A, V.Nonempty ∧ Labels X W R V ∧
      (A.card:ℝ) ≤ (boxes X W R).card * (V.card:ℝ) := by
  have maps : ∀ x ∈ A, color W R (Int.toNat x) ∈ boxes X W R := by
    intro x hx
    have hu := hh _ hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))⟩
  obtain ⟨a,h⟩ := id ha
  have hb : (boxes X W R).Nonempty := ⟨_,maps _ h⟩
  have hm : (0:ℝ) < (boxes X W R).card := by exact_mod_cast hb.card_pos
  have ha' : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  obtain ⟨c,_,hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun x : ℤ => color W R x.toNat) maps hb (b := (A.card:ℝ)/(boxes X W R).card)
    (by rw [nsmul_eq_mul,mul_div_cancel₀ _ hm.ne'])
  let V := A.filter fun x => color W R x.toNat = c
  have hs : V ⊆ A := filter_subset _ _
  have hv : (0:ℝ) < V.card := (div_pos ha' hm).trans_le hc
  refine ⟨V,hs,card_pos.mp (by exact_mod_cast hv),⟨fun _ hx => hh _ (hs hx),?_⟩,
    (div_le_iff₀' hm).mp hc⟩
  intro x hx y hy
  have hx' := hh _ (hs hx)
  have hy' := hh _ (hs hy)
  have h' := color_near (W := W) (R := R) (x := x.toNat) (y := y.toNat)
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x),Int.toNat_of_nonneg (by omega : 0 ≤ y)] at h'

def Structured (t ε : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℤ, A.Nonempty → failures X A →
    ∃ U ⊆ A, U.Nonempty ∧ (A.card:ℝ) ≤ (X:ℝ)^ε * U.card ∧
      (((k • U) - (k • U)).card:ℝ) ≤ (X:ℝ)^t

theorem structured (h : PrimitiveDirichletLZerosOnLine) {t ε : ℝ}
    (ht : rough < t) (hε : 0 < ε) (k : ℕ) : Structured t ε k := by
  obtain ⟨κ,ξ,ρ,hk,hk',hξ,hξ',hp,hp1,hp2,hgap⟩ := settings (lt_min ht
    (show rough < rough + ε by linarith))
  obtain ⟨hg1,hg2⟩ := lt_min_iff.mp hgap
  have hκ := rough_pos.trans hk
  obtain ⟨C,η,γ,hc,hη,hγ,ho⟩ := fixed_estimates h hk hk' hξ hξ'
  let s := rough
  have hs : 0 < s := rough_pos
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
  obtain ⟨n,hn⟩ := peak_reject hκ hc hη hγ hξ hp hp1 hp2 hr hr1 hr2 ho
  obtain ⟨J,hJ⟩ := hN (n+k+k+1)
  have hall : ∀ᶠ X : ℕ in atTop, ∀ i ∈ Iic N, ∀ j ∈ Iic J,
      ∀ U : Finset ℤ, ∀ hu : U.Nonempty, Labels X (wheel X) (radius X ξ) U →
      Choice hu i j n 1 ((X:ℝ)^ρ) →
        1 < (X:ℝ)^κ * ((X:ℝ)^ρ)^6 * (level hu j).law.peak :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j _ => hn i (hr3 i (mem_Iic.mp hi)) j
  filter_upwards [hall,hJ,wheel_small hp,(growth hp).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hbad hv hw hy hx A ha hh
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by positivity
  let Y := (X:ℝ)^ρ
  let Z := (X:ℝ)^(2*ξ)
  have hY : 1 ≤ Y := by unfold Y; linarith
  have hloss : Z * Y^10 ≤ (X:ℝ)^ε := by
    unfold Z Y
    rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    push_cast
    linarith
  by_cases hsmall : (A.card:ℝ) ≤ Z * Y^10
  · obtain ⟨a,hA⟩ := ha
    refine ⟨{a},singleton_subset_iff.mpr hA,singleton_nonempty _,?_,?_⟩
    · simpa using hsmall.trans hloss
    · simpa [Finset.nsmul_singleton] using Real.one_le_rpow hx' (rough_pos.trans ht).le
  obtain ⟨V,hva,hv',hl,hvsize⟩ := color_slice ha hh (wheel_pos X) (radius X ξ)
  have hvb : (A.card:ℝ) ≤ Z*Y^2*V.card :=
    hvsize.trans (mul_le_mul_of_nonneg_right (box_count hx hξ hw hy) (by positivity))
  let L : ℝ := (V.card:ℝ) / Y^8
  have hsize : L * Y^8 ≤ V.card := by unfold L;rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨U,hu,hU,i,hi,j,hj,ch⟩ := hv V hv' hl.diam L hsize
  have hsu : (V.card:ℝ) ≤ Y^2 * U.card := by
    have hmany : L * Y^6 ≤ U.card := ch.many
    have he : L * Y^8 = V.card := div_mul_cancel₀ _ (by positivity)
    rw [← he,show L * Y^8 = Y^2 * (L * Y^6) by ring]
    exact mul_le_mul_of_nonneg_left hmany (by positivity)
  have hal : (A.card:ℝ) ≤ (Z*Y^4)*U.card :=
    hvb.trans ((mul_le_mul_of_nonneg_left hsu (by positivity)).trans_eq (by ring))
  have hmany : Y^6 ≤ (U.card:ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Z*Y^4)
    rw [show Z*Y^4 * Y^6 = Z*Y^10 by ring]
    exact (not_le.mp hsmall).le.trans hal
  have ch' : Choice hU i j n 1 Y :=
    ⟨by simpa using hmany, ch.coarse, fun l hl => ch.fine l (by omega)⟩
  have hpeak := hbad i (mem_Iic.mpr hi) j (mem_Iic.mpr hj) U hU (hl.sub hu) ch'
  refine ⟨U,hu.trans hva,hU,hal.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide : 4 ≤ 10))
      (by positivity : 0 ≤ Z)).trans hloss) (by positivity)),?_⟩
  refine (small_differences hU hY (by positivity) ch hpeak).trans ?_
  unfold Y
  rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hx'
  push_cast
  linarith

end
end NinthRoot
#print axioms NinthRoot.structured
