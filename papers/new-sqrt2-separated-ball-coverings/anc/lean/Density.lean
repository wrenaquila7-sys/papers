import Boundary

/-! The finite-ball inequality and the uniform lower density argument. -/
noncomputable section
open Filter
namespace P6

def c₁ (c₂ : ℝ) := factor*c₂/3 * boundaryFactor

/-- Theorem 2(i) for any observation ball. c₂ is the absolute
payment bound in Lemma 3.2, so c₁ depends on no ball or triangulation. -/
theorem theorem2i {C : Centres} {x : Space} {r : ℝ} {P : Patch} {c₂ : ℝ}
    (hr : 1 ≤ r) (D : BallData C x r P) (h : P.Facts)
    (hc : 0 ≤ c₂) (hb : P.BoundaryBound c₂) :
    ball * C.N x (r+2) ≥ dB * ball * r^3 +
      c₀ * (P.e₅ + (P.pairs : ℝ)/5) - c₁ c₂ * r^2 := by
  have h' := P.defect h D.complete hb _ _ D.solids (D.volumes hr)
  have hn : 0 ≤ factor*c₂/3 := div_nonneg (mul_nonneg factor_pos.le hc) (by norm_num)
  have he := mul_le_mul_of_nonneg_left (boundary_bound D hr) hn
  unfold c₁
  linarith only [h', he]

namespace Centres
variable (C : Centres)

def ratio (r : ℝ) (x : Space) : ℝ := C.N x r / (ball * r^3)
def least (r : ℝ) := ⨅ x, C.ratio r x
def deltaStar := liminf C.least atTop

theorem upper : IsBoundedUnder (· ≤ ·) atTop C.least := by
  apply isBoundedUnder_of_eventually_le (a := 64 / ball)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hp : 0 < r := by linarith
  have hb : BddBelow (Set.range (C.ratio r)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (mul_pos ball_pos (pow_pos hp 3)).le
  apply (ciInf_le hb (0 : Space)).trans
  unfold ratio
  rw [div_le_iff₀ (mul_pos ball_pos (pow_pos hp 3)), ← mul_assoc, div_mul_cancel₀ _ ball_pos.ne']
  have hpow : (r+1)^3 ≤ (2*r)^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith only [hpow, C.count_bound 0 hp.le]

/-- Eliminate the shift by two, with a uniform error for radius R ≥ 3. -/
theorem unshift {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x r, 1 ≤ r → ball * C.N x (r+2) ≥ dB * ball * r^3 - K*r^2)
    (x : Space) {R : ℝ} (hr : 3 ≤ R) :
    dB * R^3 - (6*dB + K/ball)*R^2 ≤ C.N x R := by
  have ha := h x (R-2) (by linarith)
  rw [sub_add_cancel] at ha
  have hv : dB * (R-2)^3 - K/ball * (R-2)^2 ≤ C.N x R := by
    apply le_of_mul_le_mul_left _ ball_pos
    rw [mul_sub, ← mul_assoc ball (K/ball), mul_div_cancel₀ _ ball_pos.ne']
    linarith only [ha]
  have h₁ : R^3 - 6*R^2 ≤ (R-2)^3 := by linarith
  have h₂ : (R-2)^2 ≤ R^2 := by linarith
  linarith only [hv, mul_le_mul_of_nonneg_left h₁ dB_pos.le,
    mul_le_mul_of_nonneg_left h₂ (div_nonneg hk ball_pos.le)]

theorem density_of_uniform {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x r, 1 ≤ r → ball * C.N x (r+2) ≥ dB * ball * r^3 - K*r^2) :
    rhoB ≤ C.deltaStar := by
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le C.upper.isCoboundedUnder_ge
  have hden := mul_pos he ball_pos
  filter_upwards [eventually_ge_atTop (3:ℝ),
    eventually_ge_atTop ((6*dB + K/ball)/(ε*ball))] with R hr hs
  apply le_ciInf
  intro x
  have hp : 0 < R := by linarith
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mp hs) (sq_nonneg R)
  unfold ratio
  rw [le_div_iff₀ (mul_pos ball_pos (pow_pos hp 3))]
  apply le_trans _ (C.unshift hk h x hr)
  linarith only [ht, congrArg (fun a : ℝ => a*R^3) density_constant]

/-- A family of actual finite patches supplied by a Delaunay triangulation.
Only balls of radius at least one are needed. -/
def HasPatches (c₂ : ℝ) :=
  ∀ x r, 1 ≤ r → ∃ P : Patch, Nonempty (BallData C x r P) ∧ P.Facts ∧ P.BoundaryBound c₂

theorem uniform {c₂ : ℝ} (hc : 0 ≤ c₂) (h : C.HasPatches c₂) :
    ∀ x r, 1 ≤ r → ball * C.N x (r+2) ≥ dB * ball * r^3 - c₁ c₂ * r^2 := by
  intro x r hr
  obtain ⟨P,⟨D⟩,hf,hb⟩ := h x r hr
  have hm : 0 ≤ c₀ * (P.e₅ + (P.pairs : ℝ)/5) := by have := c₀_pos; positivity
  linarith only [theorem2i hr D hf hc hb, hm]

/-- Theorem 1, density part, from the finite families and their inputs. -/
theorem theorem1_density {c₂ : ℝ} (hc : 0 ≤ c₂) (h : C.HasPatches c₂) :
    5 * Real.sqrt 5 / 32 ≤ C.deltaStar ∧
    5 * Real.sqrt 5 * Real.pi / 24 ≤ ball * C.deltaStar := by
  have hk : 0 ≤ c₁ c₂ := mul_nonneg
    (div_nonneg (mul_nonneg factor_pos.le hc) (by norm_num)) boundaryFactor_pos.le
  have hd := C.density_of_uniform hk (C.uniform hc h)
  exact ⟨hd, density_constant.symm.le.trans (mul_le_mul_of_nonneg_left hd ball_pos.le)⟩

#print axioms theorem2i
#print axioms theorem1_density

end Centres
end P6
