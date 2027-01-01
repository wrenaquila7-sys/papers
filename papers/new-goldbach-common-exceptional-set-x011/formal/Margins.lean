import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 and the 29 December Half.lean.
   Apache-2.0. Covers only the power inequalities needed for the change of domain.
   Project Stage and Valid to the fields used, remove the unrelated fee proof in Scales. -/
namespace PowerCheck
noncomputable section

def domain (s δ u v : ℝ) : Prop :=
  11/20 + δ ≤ u+v ∧ u+v ≤ 23/36-δ ∧ v ≤ 11/36-δ ∧
  δ ≤ v - (2*(u+v)-1) ∧ v - (2*(u+v)-1) ≤ 1/6 + δ/100 ∧
  2*(u+v)-1 + 3*v ≤ 1+s-δ

theorem short {s κ δ b : ℝ} (hs : 1/10 ≤ s) (hs' : s ≤ 1/9)
    (hk : s < κ) (hδ : δ ≤ 1/1000) (hb : 100*b < δ) (hp : 0 < b) :
    let D := 1/9-s+δ
    100*b < D ∧ D ≤ 1 ∧ 1/10 ≤ κ ∧
    10/9-D = 1+s-δ ∧ 2*b+10/9-D-κ ≤ 1-8*b := by
  dsimp
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by ring,by linarith⟩

theorem ranges {s u v δ : ℝ} (h : domain s δ u v) (hd : 0 < δ) :
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ 2*(u+v)-1 ∧ u ≤ 1 ∧ v+δ ≤ 1 ∧
    δ ≤ 1/9 ∧ 2*(u+v)-1+δ ≤ v := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

structure Stage where
  P : ℝ
  V : ℝ
  J : ℝ
  M : ℝ
  d : ℕ
  e : ℕ
  E₁ : ℕ
  E₂ : ℕ
namespace Stage

variable (t : Stage)

def E := t.E₁*t.E₂
structure Valid (t : Stage) (X A ρ Z : ℝ) (k : ℕ) : Prop where
  P : 1 ≤ t.P ∧ t.P ≤ X
  V : 1 ≤ t.V ∧ t.V ≤ X
  J : 1 ≤ t.J ∧ 8*t.J ≤ t.V
  M : 1 ≤ t.M ∧ t.M ≤ X ∧ t.M ≤ A*t.V
  d : 0 < t.d ∧ (t.d:ℝ) ≤ X
  e : 0 < t.e ∧ (t.e:ℝ) ≤ 2*t.M
  E : t.E ∣ t.e
structure BudgetData (t : Stage) (A S R ρ : ℝ) : Prop where
  P : 0 < t.P
  V : 1 ≤ t.V
  J : 1 ≤ t.J
  M : 0 < t.M
  d : 1 ≤ (t.d:ℝ)
  e : 1 ≤ (t.e:ℝ)
  E : 1 ≤ (t.E:ℝ)
  A1 : 1 ≤ A
  JV : t.J ≤ t.V
  MV : t.M ≤ A*t.V
  EV : (t.E:ℝ) ≤ 2*A*t.V
  Spos : 0 < S
  S1 : S ≤ 1
  Rpos : 0 < R
  ρpos : 0 < ρ
  inv : 1 / (t.P*t.V) ≤ S
  edge : t.J/t.P ≤ A*S
  diagonal : t.M*t.J^2/t.P^2 * R ≤ A^3*S^2
  coarse : t.M*t.J^2/t.P^2 / ρ^2 ≤ A^3*S^4
  lower : t.V*t.J/t.P^2 ≤ A*S^4
  energy : R ≤ S^2

variable {t : Stage} {X u v δ κ₀ κ A ρ Z : ℝ} {k : ℕ}

def edgeExponent (u v : ℝ) := 2*(u+v)-1

theorem common_exponent (h : t.Valid X A ρ Z k) (hX : 0 < X) (hA : 1 ≤ A)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^edgeExponent u v) :
    t.M*t.J^2/t.P^2 ≤ A^3 * X^(edgeExponent u v + 3*v - 1) := by
  have hP : 0 < t.P := zero_lt_one.trans_le h.P.1
  have hV : 0 < t.V := zero_lt_one.trans_le h.V.1
  have hJ : 0 < t.J := zero_lt_one.trans_le h.J.1
  have hA' : 0 < A := zero_lt_one.trans_le hA
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul h.M.2.2 (pow_le_pow_left₀ hJ.le hj 2) (sq_nonneg _)
    (mul_nonneg hA'.le hV.le)).trans_eq ?_
  rw [hp,hv]
  calc
    _ = A^3 * (X^v * (X^edgeExponent u v * X^edgeExponent u v)) := by ring
    _ = A^3 * (X^(edgeExponent u v + 3*v - 1) * (X^u * X^u)) := by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX]
      rw [show v+(edgeExponent u v+edgeExponent u v) =
        edgeExponent u v+3*v-1+(u+u) by unfold edgeExponent;ring]
    _ = _ := by ring

theorem small_exponent (h : t.Valid X A ρ Z k) (hX : 0 < X)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^edgeExponent u v) :
    t.V*t.J/t.P^2 ≤ A * X^(3*v-1) := by
  have hP : 0 < t.P := zero_lt_one.trans_le h.P.1
  have hV : 0 < t.V := zero_lt_one.trans_le h.V.1
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hj hV.le).trans_eq ?_
  rw [hp,hv]
  calc
    _ = A * (X^v * X^edgeExponent u v) := by ring
    _ = A * (X^(3*v-1) * (X^u * X^u)) := by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX]
      rw [show v+edgeExponent u v = 3*v-1+(u+u) by unfold edgeExponent;ring]
    _ = _ := by ring
theorem half_data (h : t.Valid X A ρ Z k) (hX : 1000 ≤ X) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/9) (hd : domain κ₀ δ u v)
    (hk : 1/10 ≤ κ₀) (hk' : κ₀ ≤ κ) (hr : ρ = X^κ₀)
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

end Stage
structure Scales (X Y P V H J : ℝ) (U k : ℕ) (C : ℝ) : Prop where
  x : 1 ≤ X
  y : 10^6 ≤ Y
  p : Y^10000 ≤ P
  v : Y^10000 ≤ V
  h : H = P * V
  j : J = H^2 / X * Y^20
  jlo : X ≤ H^2
  jv : H^2*Y^10000 ≤ X*V
  jp : H*V*Y^10000 ≤ X
  js : H^3*Y^10000 ≤ X^2
  u₀ : H^2*V*Y^70 ≤ U
  u₁ : (U:ℝ) ≤ 2*H^2*V*Y^70
  small : C ≤ Y
  order : (k:ℝ) ≤ Y
  decay : X^300 ≤ Y^k
structure Rule (δ τ ε σ ξ θ : ℝ) (K : ℕ) : Prop where
  pos : 0 < θ
  small : θ*10000 ≤ 1/100
  gap : θ*10000 ≤ δ
  coarse : θ*10000 ≤ τ
  eps : θ*10000 ≤ ε
  cost : θ*(1 + 100*(K:ℝ)) ≤ ε
  saving : θ*10000 ≤ σ
  span : θ*10000 ≤ ξ

namespace Rule
variable {δ τ ε σ ξ θ : ℝ} {K : ℕ}

variable {x u v : ℝ} (r : Rule δ τ ε σ ξ θ K) (hx : 1 ≤ x) (hy : 10^6 ≤ x^θ)
include r hx hy

set_option maxRecDepth 4096 in
lemma scales {s : ℝ} {k : ℕ} {C : ℝ} (hC : C ≤ x^θ)
    (hk : (k:ℝ) ≤ x^θ) (hθ : 300 ≤ θ*k) (hu : domain s δ u v) :
    ∃ U : ℕ, Scales x (x^θ) (x^u) (x^v) (x^u*x^v)
      (x^(2*(u+v)-1)*(x^θ)^20) U k C := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hu
  have h0 := zero_lt_one.trans_le hx
  have hδ : 0 < δ := by linarith [r.pos,r.gap]
  have h7 : 1 ≤ x^(u+v) := Real.one_le_rpow hx (by linarith)
  have h8 : 1 ≤ x^v := Real.one_le_rpow hx (by linarith)
  have h9 : 1 ≤ x^θ := by linarith
  have ht : 1 ≤ (x^(u+v))^2*x^v*(x^θ)^70 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h7) h8) (one_le_pow₀ h9)
  refine ⟨⌈(x^(u+v))^2*x^v*(x^θ)^70⌉₊,hx,hy,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,hC,hk,?_⟩
  · rw [← Real.rpow_mul_natCast h0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.small]
  · rw [← Real.rpow_mul_natCast h0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.gap]
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le (u+v) 2,← Real.rpow_sub_one h0.ne']
    rw [mul_comm (2:ℝ) (u+v)]
    norm_num
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le]
    exact (Real.rpow_one x).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith))
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,
      ← Real.rpow_add h0,mul_comm x (x^v),← Real.rpow_add_one h0.ne']
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.gap]
  · rw [← Real.rpow_add h0,← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
    exact (Real.rpow_le_rpow_of_exponent_le hx (show _ ≤ 1 by norm_num;linarith [r.small])).trans_eq
      (Real.rpow_one _)
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,
      ← Real.rpow_add h0,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.small]
  · rw [← Real.rpow_add h0]
    exact Nat.le_ceil _
  · rw [← Real.rpow_add h0]
    have hs := Nat.ceil_lt_add_one (show 0 ≤ (x^(u+v))^2*x^v*(x^θ)^70 by positivity)
    linarith
  rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;exact hθ)

end Rule
end
end PowerCheck
#print axioms PowerCheck.short
#print axioms PowerCheck.ranges
#print axioms PowerCheck.Stage.half_data
#print axioms PowerCheck.Rule.scales
