import Profile

/-! Steps 3-5 in scalar form. H is **twice** the distance of the two lines,
s = a+b and n is the norm of the cross product of the edge vectors. -/
noncomputable section
namespace BCC
open Real Set

private lemma radial {s H μ : ℝ} (hs : 0 < s) (hH : 0 < H) (hμ : 0 < μ)
    (hr : s^2 + H^2 ≤ 16 * μ^2) :
    s^2*H/48 ≤ μ^3 * (5*c + π*c - 4*c * arctan (s/H/2)) ∧
    (s^2*H/48 = μ^3 * (5*c + π*c - 4*c * arctan (s/H/2)) →
      s = 8*μ/√5 ∧ H = 4*μ/√5) := by
  let x := arctan (s/H)
  have hx : x ∈ Ioo (0:ℝ) (π/2) := ⟨arctan_pos.mpr (by positivity), arctan_lt_pi_div_two _⟩
  have hc : 0 < cos x := cos_arctan_pos _
  have hsin := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  let R := H / cos x
  have hR : 0 < R := by unfold R; positivity
  have h₁ : R * sin x = s := by
    have e : sin x = s / H * cos x := sin_atan_eq _
    rw [e]
    unfold R
    field_simp
  have h₂ : R * cos x = H := div_mul_cancel₀ _ hc.ne'
  have hsq : R^2 = s^2 + H^2 := by
    rw [← h₁, ← h₂]
    linear_combination -R^2 * sin_sq_add_cos_sq x
  have hle : R ≤ 4*μ := by nlinarith
  have w : s^2*H/48 = R^3 * (sin x^2 * cos x)/48 := by rw [← h₁, ← h₂]; ring
  have wle : s^2*H/48 ≤ μ^3 * (4/3 * (sin x^2 * cos x)) := by
    rw [w]
    calc
      _ ≤ (4*μ)^3 * (sin x^2 * cos x)/48 := by gcongr
      _ = _ := by ring
  have tanx : tan x = s/H := tan_arctan _
  have step : μ^3 * (4/3 * (sin x^2 * cos x)) ≤
      μ^3 * (5*c + π*c - 4*c * arctan (s/H/2)) := by
    have hmax : phi x ≤ phi peak := by
      by_cases e : x = peak
      · exact le_of_eq (congrArg phi e)
      · exact (phi_strict hx e).le
    rw [phi_peak, phi, tanx] at hmax
    exact mul_le_mul_of_nonneg_left (by linarith only [hmax]) (by positivity)
  refine ⟨wle.trans step, fun he => ?_⟩
  have px : x = peak := by
    by_contra hne
    have hlt := phi_strict hx hne
    rw [phi_peak, phi, tanx] at hlt
    have hlt' := mul_lt_mul_of_pos_left hlt (show 0 < μ^3 by positivity)
    linarith only [hlt', he, wle]
  have r : R = 4*μ := by
    apply hle.eq_or_lt.resolve_right
    intro hlt
    have strict : s^2*H/48 < μ^3 * (4/3 * (sin x^2 * cos x)) := by
      rw [w]
      calc
        _ < (4*μ)^3 * (sin x^2 * cos x)/48 := by gcongr
        _ = _ := by ring
    exact (strict.trans_le step).ne he
  rw [← h₁, ← h₂, r, px, sin_peak, cos_peak]
  constructor <;> ring

/-- The numerical core with an arbitrary radius and exact equality consequences.
The two angles only need upper bounds. -/
theorem scalar_bound {a b H n μ α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hH : 0 < H) (hμ : 0 < μ)
    (hr : (a+b)^2 + H^2 ≤ 16*μ^2) (hn : n ≤ a*b)
    (hα : α ≤ 2 * arctan (b/H)) (hβ : β ≤ 2 * arctan (a/H)) :
    n*H/12 ≤ μ^3 * d₀ * (1 + (π-α-β)/5) ∧
    (n*H/12 = μ^3 * d₀ * (1 + (π-α-β)/5) →
      a = 4*μ/√5 ∧ b = 4*μ/√5 ∧ H = 4*μ/√5 ∧ n = a*b) := by
  have hi := atan_mid (div_pos hb hH) (div_pos ha hH)
  rw [← add_div, add_comm b a] at hi
  have angles : α + β ≤ 4 * arctan ((a+b)/H/2) := by linarith only [hi, hα, hβ]
  have h₁ : n*H/12 ≤ (a+b)^2*H/48 := by
    have m : 4*n ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    linarith only [mul_le_mul_of_nonneg_right m hH.le]
  obtain ⟨h₂, heq⟩ := radial (add_pos ha hb) hH hμ hr
  have h₃ : μ^3 * (5*c + π*c - 4*c * arctan ((a+b)/H/2)) ≤
      μ^3 * d₀ * (1 + (π-α-β)/5) := by
    rw [d₀_eq, mul_assoc (μ^3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left angles c_pos.le]
  refine ⟨h₁.trans (h₂.trans h₃), fun he => ?_⟩
  obtain ⟨hs, hHe⟩ := heq (h₂.antisymm (h₃.trans (he.ge.trans h₁)))
  have hm : 4*n = (a+b)^2 := by
    apply mul_right_cancel₀ hH.ne'
    linarith only [h₁, h₂, h₃, he]
  have hab : a = b := by nlinarith [sq_nonneg (a-b)]
  rw [show 8*μ/√5 = 2*(4*μ/√5) by ring] at hs
  exact ⟨by linarith, by linarith, hHe, by rw [hab] at hm ⊢; linarith⟩

end BCC
