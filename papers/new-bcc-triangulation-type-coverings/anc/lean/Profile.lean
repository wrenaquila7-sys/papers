import Angles

/-! Step 5. Factor the derivative at the target instead of splitting the
interval at sqrt(2/3). This also gives strictness on each side. -/
noncomputable section
namespace BCC
open Real Set

def c : ℝ := 16 / (75 * √5)

theorem c_pos : 0 < c := by unfold c; positivity

theorem d₀_eq : d₀ = 5*c := by unfold d₀ c; ring

def phi (x : ℝ) : ℝ :=
  4/3 * (sin x ^ 2 * cos x) + 4*c * arctan (tan x / 2)

def slopePhi (x : ℝ) : ℝ :=
  4/3 * (sin x * (2 - 3 * sin x ^ 2)) + 8*c / (4 - 3 * sin x ^ 2)

private lemma atan_half_deriv {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt (fun y => arctan (tan y / 2)) (2 / (4 - 3 * sin x ^ 2)) x := by
  convert ((hasDerivAt_tan hc.ne').div_const 2).arctan using 1
  rw [tan_eq_sin_div_cos, show 4 - 3 * sin x ^ 2 = 4 * cos x ^ 2 + sin x ^ 2 by
    linarith [sin_sq_add_cos_sq x]]
  field_simp
  ring

lemma phi_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) : HasDerivAt phi (slopePhi x) x := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩
  unfold phi slopePhi
  convert ((((hasDerivAt_sin x).pow 2).mul (hasDerivAt_cos x)).const_mul (4/3)).add
    ((atan_half_deriv hc).const_mul (4*c)) using 1
  norm_num
  linear_combination -8/3 * sin x * sin_sq_add_cos_sq x

def peak : ℝ := arctan 2

lemma peak_range : peak ∈ Ioo (0:ℝ) (π/2) :=
  ⟨arctan_pos.mpr (by norm_num), arctan_lt_pi_div_two _⟩

lemma sin_peak : sin peak = 2 / √5 := by norm_num [peak, sin_arctan]

lemma cos_peak : cos peak = 1 / √5 := by norm_num [peak, cos_arctan]

lemma sin_peak_sq : sin peak ^ 2 = 4/5 := by norm_num [peak, sin_sq_arctan]

lemma phi_peak : phi peak = 5*c + π*c := by
  have ht : tan peak / 2 = 1 := by norm_num [peak, tan_arctan]
  rw [phi, ht, arctan_one, sin_peak_sq, cos_peak, c]
  ring

private def gain (s : ℝ) : ℝ :=
  4/3 * (9*s*(s + sin peak)*(6/5 - s^2) + 16/25) / (4 - 3*s^2)

private lemma gain_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) : 0 < gain (sin x) := by
  have h := sin_sq_add_cos_sq x
  have h₁ : 0 < 6/5 - sin x ^ 2 := by linarith [sq_nonneg (cos x)]
  have h₂ : 0 < 4 - 3 * sin x ^ 2 := by linarith [sq_nonneg (cos x)]
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have hp : 0 < sin peak := by rw [sin_peak]; positivity
  unfold gain
  positivity

lemma slope_factor (x : ℝ) : slopePhi x = (sin peak - sin x) * gain (sin x) := by
  have hd : 0 < 4 - 3 * sin x ^ 2 := by linarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
  have hc : c = (8/75) * sin peak := by rw [sin_peak, c]; ring
  unfold slopePhi gain
  rw [hc]
  field_simp
  ring_nf
  rw [sin_peak_sq]
  ring

private lemma slope_witness {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2))
    (hb : b ∈ Ioo (0:ℝ) (π/2)) (hab : a < b) :
    ∃ z ∈ Ioo a b, slopePhi z = (phi b - phi a) / (b-a) := by
  have hI : Icc a b ⊆ Ioo (0:ℝ) (π/2) :=
    fun _ hz => ⟨ha.1.trans_le hz.1, lt_of_le_of_lt hz.2 hb.2⟩
  exact exists_hasDerivAt_eq_slope phi slopePhi hab
    (fun _ hz => (phi_deriv (hI hz)).continuousAt.continuousWithinAt)
    (fun _ hz => phi_deriv (hI (Ioo_subset_Icc_self hz)))

theorem phi_strict {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) (hne : x ≠ peak) :
    phi x < phi peak := by
  have hp := peak_range
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z, hz, he⟩ := slope_witness hx hp h
    have hz' : z ∈ Ioo (0:ℝ) (π/2) := ⟨hx.1.trans hz.1, hz.2.trans hp.2⟩
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hz'.1, pi_pos]) hp.2.le hz.2
    have hpos : 0 < slopePhi z := by
      rw [slope_factor]
      exact mul_pos (sub_pos.mpr hs) (gain_pos hz')
    rw [he, lt_div_iff₀ (sub_pos.mpr h)] at hpos
    linarith
  · obtain ⟨z, hz, he⟩ := slope_witness hp hx h
    have hz' : z ∈ Ioo (0:ℝ) (π/2) := ⟨hp.1.trans hz.1, hz.2.trans hx.2⟩
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hp.1, pi_pos]) hz'.2.le hz.1
    have hneg : slopePhi z < 0 := by
      rw [slope_factor]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hs) (gain_pos hz')
    rw [he, div_lt_iff₀ (sub_pos.mpr h)] at hneg
    linarith

end BCC
