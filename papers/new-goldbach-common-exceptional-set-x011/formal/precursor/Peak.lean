import OrdinaryQuant

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   BatchWalkCore and BatchWalkLabels with separate peak and cardinality tests. -/
section FileWalkSlim

namespace AdjacentPair.Walk.Reflect
open Finset
open scoped Classical
noncomputable section

variable {Y A B b L M K H ε : ℝ} {U : Finset ℤ} {i j n : ℕ}

structure Slim (hu : U.Nonempty) (i j n : ℕ) (Y b L M K A B : ℝ) : Prop where
  base : 1 ≤ Y
  fringe : b = 1/Y^4
  level : 1 ≤ K
  many : Y^6 ≤ U.card
  cap : 1 ≤ M
  pow : M ^ degree i ≤ Y
  log_pos : 0 ≤ L
  log_le : L ≤ Y
  coarse : 0 ≤ A
  coarse_size : A * (Family.level hu (i+1)).law.support.card ≤ Y
  atom : K*Y^6*B ≤ 1
  atom_pos : 0 ≤ B
  fine : ∀ l ≤ n, (B * (Family.level hu (j+1)).law.support.card)^l ≤ Y

variable {hu : U.Nonempty} (q : Slim hu i j n Y b L M K A B)
include q

theorem Slim.size : Y^6 ≤ (U.card:ℝ) :=
  q.many

theorem Slim.loss (he : 1/Y ≤ ε) :
    0 ≤ b ∧ 0 ≤ ε ∧ b ≤ ε ∧ Y*b ≤ ε ∧ Y^2*b ≤ ε ∧
    Y * (1 / (U.card:ℝ)) ≤ ε ∧ (1 / (U.card:ℝ)) ≤ 1 := by
  have hy := q.base
  have hn := hu.card_pos
  have hp : 0 < Y := by linarith
  rw [q.fringe]
  have hb : 1 / Y^4 ≤ 1 / Y := one_div_le_one_div_of_le hp (by
    exact le_self_pow₀ hy (by decide))
  have h1 : Y * (1 / Y^4) ≤ 1 / Y := by field_simp; exact one_le_pow₀ hy
  have h2 : Y^2 * (1 / Y^4) ≤ 1 / Y := by field_simp; exact hy
  have h3 : Y * (1 / (U.card:ℝ)) ≤ 1 / Y := by
    field_simp
    apply le_trans _ q.size
    exact pow_le_pow_right₀ hy (by decide)
  refine ⟨by positivity,(by positivity : 0 < 1/Y).le.trans he,hb.trans he,h1.trans he,
    h2.trans he,h3.trans he,?_⟩
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hn : (1:ℝ) ≤ U.card)).trans_eq (by norm_num)

theorem Slim.transverse (he : 1/Y ≤ ε) {l : ℕ} (hl : l ≤ n) :
    K*L*B*((Family.level hu (j+1)).law.support.card * B)^l ≤ ε := by
  have hy := q.base
  have hn := hu.card_pos
  have hL := q.log_pos
  have hK := q.level
  have hB := q.atom_pos
  rw [mul_comm ((Family.level hu (j+1)).law.support.card:ℝ) B]
  have h0 : 0 ≤ K := by linarith
  calc
    _ ≤ K*Y*B*Y := by
      apply mul_le_mul _ (q.fine _ hl) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.log_le h0) hB
    _ ≤ 1/Y := by
      apply (le_div_iff₀ (by linarith : 0 < Y)).mpr
      rw [show K*Y*B*Y*Y = K*Y^3*B by ring]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hy (by decide : 3 ≤ 6)) h0) hB) q.atom
    _ ≤ _ := he

theorem Slim.flat (he : 1/Y ≤ ε) :
    4 * ε + 2 * M^2 * b + M^3 * (1 / U.card) ≤ 7 * ε := by
  obtain ⟨hb,_,_,hy,_,hs,_⟩ := q.loss he
  have h3 : M^3 ≤ Y := (pow_le_pow_right₀ q.cap (degree_ge i)).trans q.pow
  have h2 : M^2 ≤ Y := (pow_le_pow_right₀ q.cap (by decide : 2 ≤ 3)).trans h3
  linarith only [hy,hs,mul_le_mul_of_nonneg_right h2 hb,mul_le_mul_of_nonneg_right h3
    (by positivity : (0:ℝ) ≤ 1/U.card)]

theorem Slim.cost_bound (he : 1/Y ≤ ε) :
    M ^ degree i * cost hu i A ≤ (2 * Family.badCost (i+1) + extra i) * ε := by
  have hy := q.base
  have ha := q.coarse
  have hm := q.cap
  have hn := hu.card_pos
  have hd := bad_nn (i+1)
  have hh : Y^2 * (1 / (U.card:ℝ)) ≤ ε := by
    apply le_trans _ he
    field_simp
    exact le_trans (pow_le_pow_right₀ hy (by decide)) q.size
  let d := Family.badCost (i+1)
  let D : ℝ := (Family.level hu (i+1)).law.support.card
  have hc : 0 ≤ extra i := by unfold extra; positivity
  have h0 : 0 ≤ d := hd
  have hp : 0 ≤ D := Nat.cast_nonneg _
  calc
    _ = 2 * d * (M ^ degree i * (1 / U.card)) +
        extra i * (M ^ degree i * (A * D) * (1 / U.card)) := by
      unfold cost extra d D
      ring
    _ ≤ 2 * d * ε + extra i * ε := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_right q.pow (by positivity)).trans (q.loss he).2.2.2.2.2.1
      apply mul_le_mul_of_nonneg_left _ hc
      apply le_trans _ hh
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul q.pow q.coarse_size (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by rw [add_mul]

theorem Slim.pair (he : 1/Y ≤ ε) :
    let J := M ^ degree i
    (2 + J * (Family.badCost (i+1) / U.card)) *
      (2^degree i * (ε + J*b) + J * cost hu i A) ≤ pairRate i * ε := by
  obtain ⟨hb,he',_,hyb,_,hsize,_⟩ := q.loss he
  have hy := q.base
  have ha := q.coarse
  have hm := q.cap
  have hd := bad_nn (i+1)
  have h1 : M ^ degree i * (Family.badCost (i+1) / U.card) ≤ Family.badCost (i+1) := by
    rw [div_eq_mul_one_div, mul_left_comm]
    apply mul_le_of_le_one_right hd
    apply le_trans (mul_le_mul_of_nonneg_right q.pow (by positivity))
    have h : 1/Y ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hy).trans_eq (by norm_num)
    exact (q.loss le_rfl).2.2.2.2.2.1.trans h
  have h2 : M ^ degree i * b ≤ ε :=
    (mul_le_mul_of_nonneg_right q.pow hb).trans hyb
  dsimp only
  unfold pairRate
  rw [mul_assoc,add_mul _ (_ + _),mul_assoc]
  apply mul_le_mul (add_le_add le_rfl h1)
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity))
      (q.cost_bound he)
  · unfold cost
    positivity
  · positivity

theorem Slim.long (he : 1/Y ≤ ε) (hH : 0 < H) {l : ℕ} (hl : l ≤ n) :
    longCost j l H ε L b K B (Family.level hu (j+1)).law.support.card ≤
      longRate j l H * ε := by
  have hh := q.loss he
  have hb := hh.1
  have h := (mul_le_mul_of_nonneg_right q.log_le hb).trans hh.2.2.2.1
  have h' := q.transverse he hl
  unfold longCost longRate
  rw [add_mul (H^(l+1)*4),mul_assoc _ 4]
  apply add_le_add (mul_le_mul_of_nonneg_left (by linarith only [h,h']) (by positivity))
  rw [show L * (((l+1:ℕ):ℝ)*H^(l+1)) * ((2^j+2^j:ℝ)*b) =
    (((l+1:ℕ):ℝ)*H^(l+1) * ((2:ℝ)^j+2^j)) * (L*b) by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)

open Filter Topology

omit q in
theorem peak_accuracy (i j n : ℕ) {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ {U : Finset ℤ} {hu : U.Nonempty}
      {Y b L M K A B : ℝ}, Slim hu i j n Y b L M K A B → 1/Y ≤ ε →
      Bill hu i j n H δ ε b L M K A B := by
  have small (C : ℝ) {d : ℝ} (hd : 0 < d) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ≤ d := by
    have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_id (x := (0:ℝ))).const_mul C) (s := Set.Ioi 0))
    exact ht.eventually (ge_mem_nhds hd)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l ∈ Iic n, longRate j l H * ε ≤ δ :=
    (eventually_all_finset _).mpr fun _ _ => small _ hδ
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 1 * ε ≤ 1 ∧ 7 * ε ≤ δ ∧
      pairRate i * ε ≤ ((δ / (2*H)^2)^(2^(i+1):ℕ))^2 ∧
      ∀ l ∈ Iic n, longRate j l H * ε ≤ δ :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((small _ zero_lt_one).and ((small _ hδ).and ((small _ (by positivity)).and hall)))
  obtain ⟨ε,hε,h1,h2,h3,h4⟩ := hh.exists
  refine ⟨ε,hε,by linarith only [h1],?_⟩
  intro U hu Y b L M K A B q he
  have ht : ε ≤ δ := by linarith only [hε,h2]
  exact ⟨ht,(q.loss he).2.2.1.trans ht,(q.flat he).trans h2,
    fun l hl => (q.long he hH (by omega : l ≤ n)).trans (h4 l (mem_Iic.mpr (by omega))),
    (q.pair he).trans h3⟩

end
end AdjacentPair.Walk.Reflect
end FileWalkSlim

namespace AdjacentPair.Walk
open Finset Real Filter
open AdjacentPair.Ord Selberg Reflect
open scoped Classical
noncomputable section
variable {X : ℕ} {ρ ξ κ r s C γ η ε : ℝ}
theorem peak_reject (hκ : 0 < κ) (hc : 0 < C) (he : 0 < η) (hg : 0 < γ) (hξ : 0 < ξ)
    (hρ : 0 < ρ) (hρ' : 8*ρ ≤ ξ) (hρ'' : 8*ρ ≤ 1)
    (hr : 0 < r) (hrs : r/4 ≤ s) (hr' : r/4 < 1)
    (ho : Estimates κ s C η γ ξ) :
    ∃ n : ℕ, ∀ i : ℕ, 2*r*degree i ≤ ρ → ∀ j : ℕ,
      ∀ᶠ X : ℕ in atTop, ∀ U : Finset ℤ, ∀ hu : U.Nonempty,
        Labels X (wheel X) (radius X ξ) U →
        Choice hu i j n 1 ((X:ℝ)^ρ) →
        1 < (X:ℝ)^κ * ((X:ℝ)^ρ)^6 * (Family.level hu j).law.peak := by
  obtain ⟨n,hn⟩ := gate (normCost_two hc hr hg) hg he
  refine ⟨n,fun i hi j => ?_⟩
  obtain ⟨H,δ,hH,hδ,barrier⟩ := hn j
  obtain ⟨ε,hε,hε1,accuracy⟩ := peak_accuracy i j n hH hδ
  filter_upwards [ho ε hε,crop_wheel hξ,radius_crop hξ i,radius_crop hξ j,
    (growth hρ).eventually_ge_atTop 20,(growth hρ).eventually_ge_atTop (1/(ε/2)),
    wheel_small hρ,mass_bound hr,premium_small (degree i) (half_pos hε),prime_short hr',
    log_short hρ hc γ,eventually_ge_atTop 100] with
    X ho' hwc hri hrj hy he' hw' hm hp hshort hl hx U hu hU ch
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
  obtain ⟨h,hh⟩ := id hu
  obtain ⟨ha,hb,hc',_⟩ := hU.1 h hh
  have hh' : |h| ≤ 2*X := abs_le.mpr ⟨by omega,hb.le⟩
  have hw : 0 < W := wheel_pos X
  obtain ⟨a,l,u,w⟩ := exists_window hx hw (by unfold W;omega) ha hb.le hc'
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
  by_contra! hatom
  have q : Reflect.Slim hu i j n Y (1/Y^4) L (majorCap X r) K A.peak B.peak :=
    ⟨hy1,rfl,hK,by simpa using ch.many,hs.cap,hcap,hL,hl,A.peak_pos.le,ch.coarse,hatom,
      B.peak_pos.le,ch.fine⟩
  have hz : ∀ a ∈ U, a ≠ 0 := by
    intro x h
    have hv' := (hU.1 x h).1
    omega
  apply barrier hi' hu hh hz hU.2 A.le_peak B.le_peak hε.le hε1
    (by positivity) (zero_lt_one.trans_le hK) hL (thin i hri) (thin j hrj)
    hs hd' _ (accuracy q (hε2.trans (by linarith)))
  intro x y hx' hy' hxy
  obtain ⟨hxn,hxp⟩ := restrict_prime hx'
  obtain ⟨hyn,hyp⟩ := restrict_prime hy'
  exact (hU.1 _ hxy).2.2.2 ⟨x.toNat,y.toNat,hxp,hyp,by omega⟩

end
end AdjacentPair.Walk
#print axioms AdjacentPair.Walk.peak_reject
