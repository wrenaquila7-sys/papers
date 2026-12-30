import Base

/-! The algebraic identity from Lemma 3.2. No table entries are needed. -/
noncomputable section
open Finset
namespace P6

/-- In the unmarked case U consists of the unflagged edges. In the
marked case, terms outside F can be arbitrary prices. -/
def PaymentRule (Y : ℝ) (F : Finset (Fin 6)) (P : Fin 6 → ℝ) : Prop :=
  if F = ∅ then
    ∃ (γ : Fin 6 → ℝ) (U : Finset (Fin 6)), U.Nonempty ∧
      ∀ i, P i = γ i - if i ∈ U then (Y + ∑ j, γ j) / U.card else 0
  else
    ∃ p : Fin 6 → ℝ, ∀ i ∈ F,
      P i = -(Y + ∑ j ∈ Fᶜ, P j) / F.card - p i + (∑ j ∈ F, p j) / F.card

theorem lemma32_identity {Y : ℝ} {F : Finset (Fin 6)} {P : Fin 6 → ℝ}
    (h : PaymentRule Y F P) : Y + ∑ i, P i = 0 := by
  unfold PaymentRule at h
  split at h
  · obtain ⟨γ,U,hu,hp⟩ := h
    have hn : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hu).ne'
    simp_rw [hp]
    rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, mul_div_cancel₀ _ hn]
    ring
  · next hF =>
    obtain ⟨p,hp⟩ := h
    have hn : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hF)).ne'
    rw [← sum_add_sum_compl F P, sum_congr (s₁ := F) rfl hp, sum_add_distrib,
      sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hn,
      mul_div_cancel₀ _ hn]
    ring

#print axioms lemma32_identity

end P6
