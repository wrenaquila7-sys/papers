import Half

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   Track the actual exponent through BatchWalkGap, LongInput, BatchWalkKlBudget, BatchWalkPayoff and BatchOrdLong. -/

namespace AdjacentPair.Long
open Finset Filter Projective Projective.Switch
open scoped Classical
noncomputable section
def QuantGeo : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, κ₀ = 1/9 - min δ (1/9) / 2 ∧ 0 < κ₀ ∧ κ₀ < 1/9 ∧
  ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
    ∃ ε σ : ℝ, 0 < ε ∧ 0 < σ ∧ ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ (u v J : ℝ) (L F : Finset ℕ) (M : Finset ℤ)
        (c : ℕ → ℕ → ℂ) (ω : ℕ → ℂ) (a : ℤ → ℂ)
        (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ),
      domain δ u v →
      (X:ℝ)^(2*(u+v)-1) ≤ J → J ≤ (X:ℝ)^(2*(u+v)-1+ε) →
      box X v L → coarse X κ₀ L → coarse X (v - (2*(u+v)-1) + δ) L →
      (∀ l ∈ L, Squarefree l) →
      (∀ f ∈ F, 0 < f ∧ (f:ℝ) ≤ (X:ℝ)^(1-ξ/2)) →
      (∀ m ∈ M, m ≠ 0 ∧ (|m|:ℝ) ≤ (X:ℝ)^(v+ε)) →
      (∀ f ∈ F, ‖ω f‖ ≤ (X:ℝ)^(-κ)) → (∑ f ∈ F, ‖ω f‖) ≤ 1 →
      (∀ m ∈ M, ‖a m‖ ≤ 1) →
      (∀ l ∈ L, ∀ l' ∈ L, l.Coprime l' →
        ‖c l l'‖ ≤ 1 ∧
        Smooth X K ε (-2) 2 (w₁ l l') ∧ Smooth X K ε (-2) 2 (w₂ l l') ∧
        Smooth X K ε (1/4) 64 (ψ l l')) →
      ‖geometric ((X:ℝ)^u) ((X:ℝ)^v) J L F M c ω a w₁ w₂ ψ‖ ≤
        (X:ℝ)^(u+2*v-σ)
def QuantTrans : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, κ₀ = 1/9 - min δ (1/9) / 2 ∧ 0 < κ₀ ∧ κ₀ < 1/9 ∧
  ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (u v : ℝ) (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ)
        (lo hi : ℤ) (S : Finset ℤ),
      domain δ u v →
      0 < q → (q : ℝ) ≤ (X : ℝ) ^ σ →
      box X u R → box X v V →
      coarse X κ₀ R → coarse X κ₀ V →
      coarse X (v - (2*(u+v)-1) + δ) V →
      (∀ l ∈ V, Squarefree l) →
      (∀ r ∈ R, |b r| ≤ 625) → (∀ l ∈ V, |c l| ≤ 625) →
      (X : ℤ) ≤ 16 * lo → hi ≤ 4 * (X : ℤ) →
      (X : ℝ) ^ κ ≤ S.card →
      (∀ d ∈ S, (|d| : ℝ) ≤ (X : ℝ) ^ (1-ξ)) →
        (∑ x ∈ Icc (-(6 * (X : ℤ))) (6 * (X : ℤ)),
          ((∑ d ∈ S, error q R V b c lo hi (x-d)) / (S.card : ℝ))^2)
               ≤ (X : ℝ) ^ (1 - σ)
theorem geo_explicit (h : Stage.Saving) : QuantGeo := by
  intro δ hδ
  let κ₀ := 1/9 - min δ (1/9) / 2
  have h₀ : 0 < κ₀ := by unfold κ₀;linarith [min_le_right δ (1/9)]
  have h₁ : κ₀ < 1/9 := by
    have hm : 0 < min δ (1/9) := lt_min hδ (by norm_num)
    unfold κ₀
    linarith
  have hinit : δ ≤ 1/9 → κ₀ = 1/9-δ/2 := fun h => by unfold κ₀;rw [min_eq_left h]
  refine ⟨κ₀,rfl,h₀,h₁,?_⟩
  intro κ ξ hk _ hξ _
  by_contra hn
  have fail (i : ℕ) : ∃ X : ℕ, i ≤ X ∧ ¬ Verdict X δ κ₀ κ ξ (shrink i) (δ/20) i := by
    by_contra! h'
    apply hn
    refine ⟨shrink i,δ/20,shrink_pos i,by positivity,i,?_⟩
    filter_upwards [eventually_ge_atTop i] with X hx using h' X hx
  choose x hx hfail using fail
  have hg : Tendsto x atTop atTop := tendsto_atTop_mono hx tendsto_id
  obtain ⟨i,hi⟩ := (half_along h hδ hinit h₀ hk.le hξ hg).exists
  exact hfail i hi

open Series Grid
set_option maxHeartbeats 1400000 in
theorem trans_explicit (h : QuantGeo) : QuantTrans := by
  intro δ hδ
  obtain ⟨τ,heq,ht,ht',hgeo⟩ := h δ hδ
  refine ⟨τ,heq,ht,ht',?_⟩
  intro κ ξ hk hk' hf hf'
  obtain ⟨ε,σ,he,hs,K,hK⟩ := hgeo κ ξ hk hk' hf hf'
  obtain ⟨θ,r⟩ := Rule.choose hδ ht he hs hf K
  have hθ := r.pos
  obtain ⟨k,hk0⟩ := exists_nat_gt (300/θ)
  have hk1 : 300 ≤ θ*k := (div_lt_iff₀' hθ).mp hk0 |>.le
  obtain ⟨C,hC⟩ := Series.budget k
  obtain ⟨D,hD⟩ := Series.budget K
  refine ⟨θ,hθ,?_⟩
  filter_upwards [hK,Ord.rpow_eventually hθ (10^6),Ord.rpow_eventually hθ C,
    Ord.rpow_eventually hθ D,Ord.rpow_eventually hθ k, tau_threshold hθ,eventually_ge_atTop 1]
    with X hX hY hc0 hd0 hk2 hτ hX1
  intro u v q R L b c lo hi S huv hq hq' hr hl hr' hl' hcoarse hsq hb hc hlo hhi hS hS'
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX1
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  obtain ⟨U,s⟩ := r.scales hx hY hC hc0 hk2 hk1 huv
  have hy1 : 1 ≤ (X:ℝ)^θ := by linarith
  have hsize : ∀ f ∈ shifts q S, 0 < f ∧ (f:ℝ) ≤ 2*(X:ℝ)^(1-ξ) := by
    intro f hmem
    obtain ⟨ha,hb'⟩ := shift_bounds hq hS' hmem
    exact ⟨ha,(le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq)).trans hb'⟩
  have hs' : ∀ d ∈ S, |d| ≤ X := by
    intro d hd
    exact_mod_cast (hS' _ hd).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (show 1-ξ ≤ 1 by linarith)).trans_eq
        (Real.rpow_one _))
  have h20 := r.bound20 hx le_rfl
  rw [Real.rpow_sub hx0,Real.rpow_one]
  apply s.finite_bound hq hq' (by exact_mod_cast hlo) (by exact_mod_cast hhi) hτ rfl
    ((r.bound20 hx hk.le).trans hS) hs' (fun f hf0 =>
      (hsize f hf0).2.trans (r.shift_small hx hY).1)
    (by positivity) (r.margin hx hY u v) hr hl hb hc
    (fun i hi p hp hp' => h20.trans_lt (hr' i hi p hp hp'))
    (fun i hi p hp hp' => h20.trans_lt (hl' i hi p hp hp')) hcoarse
    he.le hD (r.cost_bound hx hd0)
  intro a w₁ w₂ ψ ha hw
  let J := (X:ℝ)^(2*(u+v)-1)*((X:ℝ)^θ)^20
  let M := modes ((X:ℝ)^v*((X:ℝ)^θ)^60)
  let g := actual ((X:ℝ)^u) ((X:ℝ)^v) J L (shifts q S) M c (freq q S)
  have hJ : (X:ℝ)^(2*(u+v)-1) ≤ J :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy1)
  have hJ' : J ≤ (X:ℝ)^(2*(u+v)-1+ε) := by
    unfold J
    rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.eps]
  have hm (m : ℤ) (hm : m ∈ M) : m ≠ 0 ∧ |(m:ℝ)| ≤ (X:ℝ)^(v+ε) := by
    obtain ⟨hm0,hm'⟩ := mem_erase.mp hm
    refine ⟨hm0,((mem_band (by positivity)).mp hm').trans ?_⟩
    rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.eps]
  have hw' : Distribution (shifts q S) (freq q S) :=
    ⟨fun _ _ => (freq_cap hq S _).1,freq_mass q S⟩
  have hfreq (f : ℕ) (_ : f ∈ shifts q S) : ‖g.ω f‖ ≤ (X:ℝ)^(-κ) := by
    obtain ⟨ha',hb'⟩ := freq_cap hq S f
    change ‖(freq q S f:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha',Real.rpow_neg hx0.le,← one_div]
    exact hb'.trans (one_div_le_one_div_of_le (by positivity) hS)
  exact (hX u v J L (shifts q S) M g.c g.ω a w₁ w₂ ψ huv hJ hJ' hl hl' hcoarse hsq
    (fun f hm' => ⟨(hsize f hm').1,(hsize f hm').2.trans (r.shift_small hx hY).2⟩)
    hm hfreq (Grid.actual_mass hw') ha hw).trans (r.full_price hx u v)

theorem known_trans : QuantTrans := trans_explicit (geo_explicit Projective.Stage.saving)
end
end AdjacentPair.Long

namespace AdjacentPair.Ord
open Finset MeasureTheory Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section
theorem transfer_explicit (hL : Long.QuantTrans) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, κ₀ = 1/9 - min δ (1/9) / 2 ∧ 0 < κ₀ ∧ κ₀ < 1/9 ∧
    ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
      ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
        ∀ {M W U D : ℕ} {A : Finset ℤ} {E : Set Torus},
        0 < M → 0 < W → (D : ℝ) ≤ (X : ℝ)^(1-ξ) → Walk.Shifts X W D κ A →
        MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
        ∀ (u v : ℝ) (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ) (lo hi : ℤ),
        Long.domain δ u v →
        0 < q → (q : ℝ) ≤ (X : ℝ)^σ → q ≤ U →
        Long.box X u R → Long.box X v V →
        Long.coarse X κ₀ R → Long.coarse X κ₀ V →
        Long.coarse X (v - (2*(u+v)-1) + δ) V →
        (∀ l ∈ V, Squarefree l) →
        (∀ r ∈ R, |b r| ≤ 625) → (∀ l ∈ V, |c l| ≤ 625) →
        (X : ℤ) ≤ 16 * lo → hi ≤ 4 * (X : ℤ) →
        mass (shifted A (expenseSeries q R V b c lo hi)) E ≤
          2 * ((X : ℝ)^(1-σ) + 4 * (2 * q * (1250*1250 : ℝ))^2 * ((M : ℝ) * W)) := by
  obtain ⟨κ₀,heq,h₀,h₁,h⟩ := hL δ hδ
  refine ⟨κ₀,heq,h₀,h₁,?_⟩
  intro κ ξ hκ hκ' hξ hξ'
  obtain ⟨σ,hσ,ht⟩ := h κ ξ hκ hκ' hξ hξ'
  refine ⟨σ,hσ,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with X hX h1
  intro M W U D A E hM hW hD hA he hE u v q R V b c lo hi hdom hq hq' hU hR hV
    hr hv hv' hsq hb hc hl hu
  have hD' : D ≤ X := Nat.cast_le (α := ℝ) |>.mp (hD.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr h1 : 1 ≤ (X : ℝ)) (show 1-ξ ≤ 1 by linarith)))
  have hdiam (d) (hd : d ∈ A) : |d| ≤ (X : ℤ) :=
    (hA.2 d hd).1.trans (Int.ofNat_le.mpr hD')
  have hsize (d) (hd : d ∈ A) : (|d| : ℝ) ≤ (X : ℝ)^(1-ξ) := by
    refine le_trans ?_ hD
    exact_mod_cast (hA.2 d hd).1
  refine (long_shifted hM hW hq hU he hE hl hu hdiam
    (hX u v q R V b c lo hi A hdom hq hq' hR hV hr hv hv' hsq hb hc hl hu hA.1 hsize)).trans ?_
  have hh := mainValue_bound h1 hR hV hb hc
  gcongr
theorem trials_explicit (hL : Long.QuantTrans) (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, κ₀ = 1/9 - min δ (1/9) / 2 ∧ 0 < κ₀ ∧ κ₀ < 1/9 ∧
    ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
      ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
        ∀ {M W U D Q : ℕ} {A : Finset ℤ} {E : Set Torus},
        0 < M → 0 < W → (D : ℝ) ≤ (X : ℝ)^(1-ξ) → Walk.Shifts X W D κ A →
        MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
        (Q:ℝ) ≤ (X:ℝ)^σ → Q ≤ U →
        longTrial X Q δ κ₀ A E (longCost X Q M W σ) := by
  obtain ⟨k₀,heq,h₀,h₁,h⟩ := transfer_explicit hL hδ
  refine ⟨k₀,heq,h₀,h₁,?_⟩
  intro κ ξ hk hk' hξ hξ'
  obtain ⟨σ,hσ,h⟩ := h κ ξ hk hk' hξ hξ'
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h] with X hx
  intro M W U D Q A E hM hW hD ha he hE hQ hU u v q R V hd hp hq hr hv hc ht ht' hl
  have hh := hx hM hW hD ha he hE u v q R V (fun _ => 1) (fun _ => 1)
    ((leftEnd X:ℤ)+1) (rightEnd X) hd hp ((Nat.cast_le.mpr hq).trans hQ)
    (hq.trans hU) hr hv hc ht ht' hl (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (by unfold leftEnd;omega) (by unfold rightEnd;omega)
  refine hh.trans ?_
  unfold longCost
  gcongr

end
end AdjacentPair.Ord
#print axioms AdjacentPair.Long.known_trans
