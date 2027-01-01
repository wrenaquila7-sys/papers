import Translation

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   BatchOrbitExponents and BatchWalkKlBudget with a wider range for the roughness exponent. The analytic stage estimate and the saving in pay are unchanged. -/

namespace AdjacentPair.Projective.Stage
open Finset Filter Long
open scoped Classical
noncomputable section
variable {t : Stage} {X u v δ κ₀ κ A ρ Z m : ℝ} {k : ℕ}
theorem half_data (h : t.Valid X A ρ Z k) (hX : 1000 ≤ X) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/9) (hd : Long.domain δ u v)
    (hk : κ₀ = 1/9-δ/2) (hk' : κ₀ ≤ κ) (hr : ρ = X^κ₀)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^(2*(u+v)-1)) :
    t.BudgetData A (X^(-δ/10)) (X^(-κ)) ρ := by
  have hX' : 1 ≤ X := by linarith
  have hx : 0 < X := by linarith
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hP : 0 < t.P := zero_lt_one.trans_le h.P.1
  have hE : 1 ≤ (t.E:ℝ) := by
    exact_mod_cast (show 1 ≤ t.E from Nat.pos_of_dvd_of_pos h.E h.e.1)
  have he : (t.E:ℝ) ≤ 2*A*t.V := by
    have hle : (t.E:ℝ) ≤ t.e := Nat.cast_le.mpr (Nat.le_of_dvd h.e.1 h.E)
    linarith [h.e.2,h.M.2.2]
  have hcore := common_exponent h hx hA hp hv hj
  have hlower := small_exponent h hx hp hv hj
  obtain ⟨hw,hw',hv',_,_,hjv⟩ := hd
  refine ⟨hP,h.V.1,h.J.1,zero_lt_one.trans_le h.M.1,
    by exact_mod_cast (show 1 ≤ t.d from h.d.1),by exact_mod_cast (show 1 ≤ t.e from h.e.1),hE,hA,
    by linarith [h.J.1,h.J.2],h.M.2.2,he,by positivity,?_,by positivity,
    by rw [hr];positivity,?_,?_,?_,?_,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hX' (show -δ/10 ≤ 0 by linarith)).trans_eq
      (Real.rpow_zero X)
  · rw [hp,hv,one_div,← Real.rpow_add hx,← Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by linarith)
  · rw [div_le_iff₀ hP,hp,mul_assoc,← Real.rpow_add hx]
    exact hj.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX' (by linarith)) hA'.le)
  · refine (mul_le_mul_of_nonneg_right hcore (by positivity : 0 ≤ X^(-κ))).trans ?_
    rw [mul_assoc,← Real.rpow_add hx,← Real.rpow_mul_natCast hx.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hX'
      (by unfold edgeExponent;push_cast;linarith)
  · refine (div_le_div_of_nonneg_right hcore (sq_nonneg ρ)).trans ?_
    rw [hr,mul_div_assoc,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX'
      (by unfold edgeExponent;push_cast;linarith)
  · refine hlower.trans (mul_le_mul_of_nonneg_left ?_ hA'.le)
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by push_cast;linarith)
  · rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by push_cast;linarith)
theorem half_budget_le {X u v δ κ₀ κ Z : ℝ} {k : ℕ}
    (h : t.Valid X A ρ Z k) (hX : 1000 ≤ X) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/9) (hd : Long.domain δ u v)
    (hk : κ₀ = 1/9-δ/2) (hk' : κ₀ ≤ κ) (hr : ρ = X^κ₀)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^(2*(u+v)-1))
    (h₁ : t.energy ≤ X^(-κ)*m) (h₂ : t.energy ≤ m^2) (hm : t.mass ≤ m) :
    t.budget ρ ≤ 100*A^4 * (t.P*t.V^2/t.e) * X^(-δ/10) *
      (m + Real.sqrt (m / t.d)) :=
  budget_data_le (half_data h hX hA hδ hδ' hd hk hk' hr hp hv hj) h₁ h₂ hm

end
end AdjacentPair.Projective.Stage

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section
structure HalfTicket (X : ℕ) (u v δ κ₀ κ A ρ Z η : ℝ) (k : ℕ) : Prop where
  large : 1000 ≤ (X:ℝ)
  factor : 1 ≤ A
  cost : 1 ≤ Z
  dpos : 0 < δ
  dsmall : δ ≤ 1/9
  area : domain δ u v
  init : κ₀ = 1/9-δ/2
  rank : κ₀ ≤ κ
  rough : ρ = (X:ℝ)^κ₀
  estimate : Stage.Estimate X A ρ Z k
  aggregate : Aggregate X η
namespace Packet

variable {p : Packet} {u v δ κ₀ κ A ρ Z η : ℝ} {k : ℕ}

lemma Data.half_claim (h : p.Data A ρ Z k) (t : HalfTicket p.X u v δ κ₀ κ A ρ Z η k)
    (hp : p.P = (p.X:ℝ)^u) (hv : p.V = (p.X:ℝ)^v)
    (hj : p.J ≤ A*(p.X:ℝ)^(2*(u+v)-1))
    (hw : ∀ f ∈ p.F, ‖p.ω f‖ ≤ (p.X:ℝ)^(-κ))
    (hm : (∑ f ∈ p.F, ‖p.ω f‖) ≤ 1) :
    ‖p.original‖ ≤ pay p.X u v δ A Z η := by
  have hZ := t.cost
  have hP := h.P.1
  have hV := h.V.1
  rw [pay,← hp,← hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (t.aggregate p.F p.ω h.F hm) (by positivity))
  apply h.pack_le (by positivity)
  intro g a
  have ht := h.valid a
  have hb := Stage.half_budget_le ht t.large t.factor t.dpos t.dsmall t.area t.init t.rank
    t.rough hp hv hj (lower_energy a (by positivity) hw) (lower_energy_sq a) (lower_mass a)
  apply (t.estimate _ ht).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Z)).trans_eq
  simp only [stage,cost]
  ring
end Packet
namespace Source
variable {p : Source} {A ρ Z u v δ κ₀ κ η : ℝ} {k : ℕ}
lemma Ready.half_estimate (h : p.Ready A ρ Z k) (b : HalfTicket p.X u v δ κ₀ κ A ρ Z η k)
    (hp : p.P = (p.X:ℝ)^u) (hv : p.V = (p.X:ℝ)^v)
    (hj : p.J ≤ A*(p.X:ℝ)^(2*(u+v)-1))
    (ht : ∀ n : ℕ, 0 < n → n ≤ p.X → (n.divisors.card:ℝ) ≤ (p.X:ℝ)^η)
    (hw : ∀ f ∈ p.F, ‖p.ω f‖ ≤ (p.X:ℝ)^(-κ))
    (hm : (∑ f ∈ p.F, ‖p.ω f‖) ≤ 1) :
    ‖p.input‖ ≤ 2*(p.X:ℝ)^η * pay p.X u v δ A Z η := by
  have hx : 0 < p.X := by exact_mod_cast (show (0:ℝ) < p.X by linarith [b.large])
  have hc := bin_size hx ht
  have hnn := pay_nn p.X u v δ A Z η b.cost
  rw [p.gather (zero_lt_one.trans_le h.J.1) h.M]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hnn)
  rw [← nsmul_eq_mul,← sum_const]
  apply norm_sum_le_of_le
  intro t _
  by_cases h' : (contents p.M p.X t).Nonempty
  · exact (h.packet_data h').half_claim b hp hv hj hw hm
  rw [p.quiet h',norm_zero]
  exact hnn
end Source
structure HalfScale (X : ℕ) (δ κ₀ ξ ε A Z : ℝ) (k : ℕ) : Prop where
  large : 1000 ≤ (X:ℝ)
  dpos : 0 < δ
  init : δ ≤ 1/9 → κ₀ = 1/9 - δ/2
  xpos : 0 < ξ
  epos : 0 < ε
  factor : 1 ≤ A
  cost : 1 ≤ Z
  width : (X:ℝ)^(ε*(k+1:ℝ)) ≤ A
  small : 8*A ≤ (X:ℝ)^δ
  budget : A^2 ≤ (X:ℝ)^(ξ/2)
  shift : Z ≤ (X:ℝ)^δ
  final : 200*Z*A^4 ≤ (X:ℝ)^(δ/100)
  estimate : Stage.Estimate X A ((X:ℝ)^κ₀) Z k
  aggregate : Aggregate X (δ/100)
  tau : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card:ℝ) ≤ (X:ℝ)^(δ/100)

namespace HalfScale

variable {X k : ℕ} {δ κ₀ κ ξ ε A Z u v J : ℝ} (s : HalfScale X δ κ₀ ξ ε A Z k)
include s

lemma hx : 1 ≤ (X:ℝ) := by linarith [s.large]
lemma pos : 0 < (X:ℝ) := zero_lt_one.trans_le s.hx

lemma inflate (e : ℝ) : (X:ℝ)^(e+ε) ≤ A*(X:ℝ)^e := by
  rw [Real.rpow_add s.pos,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ s.width
  exact Real.rpow_le_rpow_of_exponent_le s.hx
    (le_mul_of_one_le_right s.epos.le (by simp))

lemma jet {a b : ℝ} {f : ℝ → ℂ} (h : Smooth X k ε a b f) (y : ℝ) : Jet k f y A := by
  refine ⟨h.diff,fun j hj => (h.bound j hj y).trans ?_⟩
  apply le_trans _ s.width
  exact Real.rpow_le_rpow_of_exponent_le s.hx
    (mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast hj) le_rfl) s.epos.le)

lemma cut {f : ℝ → ℂ} (h : Smooth X k ε (-2) 2 f) : Cut k A f :=
  ⟨s.jet h,fun _y hy => h.off _ (fun hm => (not_le.mpr hy) (abs_le.mpr hm))⟩

lemma rough {r : ℕ} (hj : (X:ℝ)^(2*(u+v)-1) ≤ J)
    (hr : (X:ℝ)^(v-(2*(u+v)-1)+δ) < r) :
    Z*((X:ℝ)^v/J) < r := by
  have hx := s.pos
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hj
  apply lt_of_le_of_lt _ hr
  rw [Real.rpow_add hx,Real.rpow_sub hx,mul_comm _ ((X:ℝ)^δ)]
  exact mul_le_mul s.shift (div_le_div_of_nonneg_left (by positivity) (by positivity) hj)
    (by positivity) (by positivity)

lemma smallF (hj : J ≤ A*(X:ℝ)^(2*(u+v)-1)) {f : ℕ}
    (hf : (f:ℝ) ≤ (X:ℝ)^(1-ξ/2)) :
    (f:ℝ)*(A*(X:ℝ)^v)*J ≤ ((X:ℝ)^u)^2*((X:ℝ)^v)^3 := by
  have hx := s.pos
  have ha := s.factor
  calc
    _ ≤ (f:ℝ)*(A*(X:ℝ)^v)*(A*(X:ℝ)^(2*(u+v)-1)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (f:ℝ)*A^2*((X:ℝ)^v*(X:ℝ)^(2*(u+v)-1)) := by ring
    _ ≤ (X:ℝ)^(1-ξ/2)*(X:ℝ)^(ξ/2)*((X:ℝ)^v*(X:ℝ)^(2*(u+v)-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hf s.budget (sq_nonneg _) (by positivity))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
      push_cast
      ring_nf

lemma temp (hd : domain δ u v) (hj : J ≤ A*(X:ℝ)^(2*(u+v)-1)) :
    8*J ≤ (X:ℝ)^v ∧ A*(X:ℝ)^v ≤ X := by
  have hx := s.pos
  have ha := s.factor
  obtain ⟨_,_,hv,hj',_⟩ := hd
  constructor
  · apply (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right s.small (by positivity : 0 ≤ (X:ℝ)^(2*(u+v)-1))).trans
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le s.hx (by linarith)
  apply (mul_le_mul_of_nonneg_right (show A ≤ (X:ℝ)^δ by linarith [s.small])
    (by positivity : 0 ≤ (X:ℝ)^v)).trans
  rw [← Real.rpow_add hx]
  exact (Real.rpow_le_rpow_of_exponent_le s.hx (show δ+v ≤ 1 by linarith)).trans_eq
    (Real.rpow_one _)

lemma ticket (hd : domain δ u v) (hk : κ₀ ≤ κ) :
    HalfTicket X u v δ κ₀ κ A ((X:ℝ)^κ₀) Z (δ/100) k := by
  have hδ : δ ≤ 1/9 := by linarith [hd.1,hd.2.1]
  exact ⟨s.large,s.factor,s.cost,s.dpos,hδ,hd,s.init hδ,hk,rfl,s.estimate,s.aggregate⟩
end HalfScale
lemma HalfScale.verdict {X K : ℕ} {δ κ₀ κ ξ ε A Z : ℝ}
    (s : HalfScale X δ κ₀ ξ ε A Z K) (hk : κ₀ ≤ κ) :
    Verdict X δ κ₀ κ ξ ε (δ/20) K := by
  intro u v J L F M c ω a w₁ w₂ ψ hd hJ hJ' hL hρ hr hsq hF hM hw hm ha hs
  let p : Source := ⟨X,(X:ℝ)^u,(X:ℝ)^v,J,L,F,M,c,ω,a,w₁,w₂,ψ⟩
  have hδ := s.dpos
  have hξ := s.xpos
  have hx := s.hx
  have hu : 0 ≤ u := by linarith [hd.1,hd.2.2.1]
  have hj : 0 ≤ 2*(u+v)-1 := by linarith [hd.1]
  have hv : 0 ≤ v := by linarith [hd.2.2.2.1]
  have huv : u ≤ 1 := by linarith [hd.2.1]
  have hvv : v ≤ 1 := by linarith [hd.2.2.1]
  have hj' := hJ'.trans (s.inflate _)
  obtain ⟨h₁,h₂⟩ := s.temp hd hj'
  have hle {t : ℝ} (ht : t ≤ 1) : (X:ℝ)^t ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx ht).trans_eq (Real.rpow_one _)
  have hmb (m : ℤ) (hn : m ∈ M) : (m.natAbs:ℝ) ≤ A*(X:ℝ)^v := by
    have he := (hM m hn).2.trans (s.inflate v)
    simpa only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] using he
  have hb (z : Duo) (hz : z ∈ p.levels) :=
    hs _ (mem_product.mp (mem_filter.mp hz).1).1 _
      (mem_product.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2
  have ready : p.Ready A ((X:ℝ)^κ₀) Z K := by
    refine ⟨⟨Real.one_le_rpow hx hu,hle huv⟩,⟨Real.one_le_rpow hx hv,hle hvv⟩,
      ⟨(Real.one_le_rpow hx hj).trans hJ,h₁⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun l hl => ⟨(hL l hl).1,(hL l hl).2,hsq l hl⟩
    · exact fun l hl r hr' hd' =>
        ⟨(hρ l hl r hr' hd').le,s.rough hJ (hr l hl r hr' hd')⟩
    · intro f hf
      exact mem_Icc.mpr ⟨(hF f hf).1,Nat.cast_le.mp ((hF f hf).2.trans (hle (by linarith)))⟩
    · exact fun f hf => s.smallF hj' (hF f hf).2
    · intro m hn
      exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hM m hn).1,Nat.cast_le.mp ((hmb m hn).trans h₂)⟩
    · exact fun m hn => ⟨hmb m hn,ha m hn⟩
    · exact fun z hz => (hb z hz).1
    intro z hz
    obtain ⟨_,h₁,h₂,h₃⟩ := hb z hz
    exact ⟨s.cut h₁,s.cut h₂,s.jet h₃,h₃.off⟩
  exact (ready.half_estimate (s.ticket hd hk) rfl rfl hj' s.tau hw hm).trans
    (pay_bound s.hx rfl rfl s.dpos s.final)
lemma half_along (h : Stage.Saving) {δ κ₀ κ ξ : ℝ}
    (hδ : 0 < δ) (hi : δ ≤ 1/9 → κ₀ = 1/9-δ/2)
    (hk : 0 < κ₀) (hκ : κ₀ ≤ κ) (hξ : 0 < ξ)
    {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) :
    ∀ᶠ i : ℕ in atTop, Verdict (x i) δ κ₀ κ ξ (shrink i) (δ/20) i := by
  let X : Gauge := ⟨fun i => (x i:ℝ),tendsto_natCast_atTop_atTop.comp hx⟩
  let A := fun i => (X i)^(vanishing i)
  let ρ := fun i => (X i)^κ₀
  have ha : Slow X A := slow_diagonal X (n := fun i => i) tendsto_id
  have hr : ∀ᶠ i : ℕ in atTop, 1 ≤ ρ i :=
    X.large.mono fun _ h => Real.one_le_rpow h hk.le
  obtain ⟨Z,hz,he⟩ := h X (k := fun i => i) ha hr tendsto_id
  have h₁ := (slow_const X (by norm_num : (1:ℝ) ≤ 8)).mul ha
  have h₂ := ((slow_const X (by norm_num : (1:ℝ) ≤ 200)).mul hz).mul (ha.pow 4)
  have hη : 0 < δ/100 := by positivity
  filter_upwards [X.grow.eventually (eventually_ge_atTop 1000),ha.large,hz.large,he,
    h₁.small _ hδ,(ha.pow 2).small _ (half_pos hξ),hz.small _ hδ,h₂.small _ hη,
    hx.eventually (Stage.budget_sum_le hη),hx.eventually (Ord.tau_small hη)]
      with i hX hA hZ hi' hw hb hs hf hsum hτ
  have hwidth : (x i:ℝ)^(shrink i*(i+1:ℝ)) ≤ A i := by
    rw [shrink,div_mul_cancel₀ _ (by positivity)]
  have t : HalfScale (x i) δ κ₀ ξ (shrink i) (A i) (Z i) i :=
    ⟨hX,hδ,hi,hξ,shrink_pos i,hA,hZ,hwidth,hw,hb,hs,hf,hi',hsum,hτ⟩
  exact t.verdict hκ

end
end AdjacentPair.Projective.Switch
#print axioms AdjacentPair.Projective.Switch.half_along
