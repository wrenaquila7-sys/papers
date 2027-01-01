import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.Dispersion

/- Counts for single failures. The global convention is [4,N], as in 2611.01316. -/
open Finset Filter
open scoped Classical
namespace NinthRoot
open AdjacentPair

noncomputable def block (X : ℕ) := (Ico X (2 * X)).filter fun m => Even m ∧ bad m
noncomputable def exceptions (N : ℕ) := (Icc 4 N).filter fun m => Even m ∧ bad m

theorem split_count (N : ℕ) :
    (exceptions N).card ≤ (exceptions (N / 2)).card + (block (N / 2 + 1)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro m hm
  simp only [exceptions, block, mem_union, mem_filter, mem_Icc, mem_Ico] at hm ⊢
  rcases hm with ⟨⟨h₁,h₂⟩,hb⟩
  by_cases h : m ≤ N / 2
  · exact Or.inl ⟨⟨h₁,h⟩,hb⟩
  · exact Or.inr ⟨⟨by omega,by omega⟩,hb⟩

/-- A fixed positive exponent survives summation over the successive halving intervals. -/
theorem sum_blocks {t : ℝ} (ht : 0 < t)
    (hb : ∀ᶠ X : ℕ in atTop, ((block X).card : ℝ) ≤ (X:ℝ)^t) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ((exceptions N).card : ℝ) ≤ C * (N:ℝ)^t := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hb
  let a := (1/2:ℝ)^t
  have ha : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht
  let C := max (2*(T:ℝ)+8) (1/(1-a))
  have hc : 2*(T:ℝ)+8 ≤ C := le_max_left _ _
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  have ha' : C*a+1 ≤ C := by
    have h := (div_le_iff₀ (sub_pos.mpr ha)).mp (show 1/(1-a) ≤ C from le_max_right _ _)
    linarith
  refine ⟨C,hc',?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    by_cases hs : N ≤ 2*T+8
    · have hcard : (exceptions N).card ≤ N := by
        have := card_filter_le (s := Icc 4 N) (fun m => Even m ∧ bad m)
        rw [Nat.card_Icc] at this
        exact this.trans (by omega)
      have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      calc
        _ ≤ (N:ℝ) := by exact_mod_cast hcard
        _ ≤ 2*(T:ℝ)+8 := by exact_mod_cast hs
        _ ≤ C := hc
        _ ≤ _ := le_mul_of_one_le_right hc'.le (Real.one_le_rpow hx ht.le)
    have hl := ih (N/2) (by omega) (by omega)
    have hs' : ((N/2:ℕ) : ℝ) ≤ 1/2 * (N:ℝ) := by
      have h : (2:ℝ) * ((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
      linarith
    have hr := hT (N/2+1) (by omega)
    have hn : ((N/2+1:ℕ):ℝ) ≤ N := by exact_mod_cast (show N/2+1 ≤ N by omega)
    calc
      _ ≤ ((exceptions (N/2)).card:ℝ) + ((block (N/2+1)).card:ℝ) := by
        exact_mod_cast split_count N
      _ ≤ C * ((N/2:ℕ):ℝ)^t + ((N/2+1:ℕ):ℝ)^t := add_le_add hl hr
      _ ≤ C * (1/2 * (N:ℝ))^t + (N:ℝ)^t :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs' ht.le)
          hc'.le) (Real.rpow_le_rpow (by positivity) hn ht.le)
      _ = (C*a+1)*(N:ℝ)^t := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)]
        unfold a
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' (by positivity)

end NinthRoot
#print axioms NinthRoot.sum_blocks
