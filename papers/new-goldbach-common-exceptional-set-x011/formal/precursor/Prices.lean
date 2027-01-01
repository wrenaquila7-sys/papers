import Endpoint
import Approx

/- Explicit uniform amplitudes for the four individual inserted functions.
   The old recursion is evaluated first. Clipping it is a separate operation. -/
namespace AdjacentPair.Shares.Fixed
open Finset Filter MeasureTheory
open scoped Classical
noncomputable section
variable {n k : ℕ} {f : (Fin n → ℝ) → ℝ} {C : ℝ}

structure Entry (f : (Fin n → ℝ) → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  support : ∀ x, f x ≠ 0 → x ∈ available n
  bound : ∀ x, |f x| ≤ C

def clip (f : (Fin n → ℝ) → ℝ) := (region n).indicator f

theorem Entry.clip_real (h : Entry f C) : Realizable (lift (clip f)) := by
  apply Local.realize
  apply local_of_measurable (h.meas.indicator (isOpen_region n).measurableSet) (C := C)
  · intro x
    by_cases hx : x ∈ region n
    · rw [Set.indicator_of_mem hx]
      exact h.bound x
    rw [Set.indicator_of_notMem hx,abs_zero]
    exact (abs_nonneg _).trans (h.bound x)
  · exact fun _ hh => Set.mem_of_indicator_ne_zero hh

def chooseR (k j : ℕ) := ((k.choose j):ℝ)
theorem Entry.lift_bound (h : Entry f C) (x : Fin k → ℝ) :
    |lift f k x| ≤ chooseR k n * C := by
  have hC := (abs_nonneg _).trans (h.bound 0)
  unfold lift chooseR
  split
  · refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun (t : Fin n ↪o Fin k) _ => h.bound (x ∘ t))).trans ?_)
    rw [sum_const,card_univ,Projection.card_embeddings,nsmul_eq_mul]
  · rw [abs_zero]; positivity

def f1 : (Fin 1 → ℝ) → ℝ := subtractLower 0 1 (fun z => pair (z 0))
def f2 : (Fin 2 → ℝ) → ℝ := subtractLower oneMark 2 (fun z => triple (z 0) (z 1))
def f3 : (Fin 3 → ℝ) → ℝ := subtractLower twoMarks 3 (fun _ => 0)
def f4 : (Fin 4 → ℝ) → ℝ := subtractLower threeMarks 4 (fun _ => 0)

theorem entry_step {g : Weight} (hg : Bounded g) (hm : Measurable f) (hc : 0 ≤ C)
    (h : ∀ x ∈ domain (1/9) n, |f x - (1 + g (n+1) (complete x))| ≤ C) :
    Entry (subtractLower g n f) C := by
  refine ⟨(hm.sub (measurable_const.add
    ((hg _).1.comp continuous_complete.measurable))).indicator (measurableSet_available _),
    fun x hx => Set.mem_of_indicator_ne_zero hx,?_⟩
  intro x
  unfold subtractLower
  by_cases hx : x ∈ available n
  · rw [Set.indicator_of_mem hx]
    exact h x hx.1
  rw [Set.indicator_of_notMem hx,abs_zero]
  exact hc

theorem price_one : Entry f1 1 := by
  apply entry_step realizable_zero.1 pair_meas (by norm_num)
  intro z hz
  have hh : z 0 < 1 - z 0 := by
    simpa only [complete, Fin.snoc_castSucc,Fin.snoc_last,Fin.sum_univ_one] using
        hz.1 (Fin.castSucc_lt_last (0 : Fin 1))
  simp only [Pi.zero_apply,add_zero,pair]
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

set_option maxHeartbeats 700000 in
theorem triple_small (x y : ℝ) (hx : 1/9 < x) (hy : x < y) : |triple x y| ≤ 1 := by
  unfold triple
  dsimp only
  rw [abs_le]
  split
  · constructor <;> linarith
  split
  · simp only [max_def]
    split_ifs <;> constructor <;> linarith
  · norm_num

theorem price_two : Entry f2 5 := by
  apply entry_step realizable_oneMark.1 triple_meas (by norm_num)
  intro z hz
  have hx : 1/9 < z 0 := by simpa [complete] using hz.2 (Fin.castSucc 0)
  have hy : z 0 < z 1 := by
    simpa only [complete,Fin.snoc_castSucc] using
      hz.1 (Fin.castSucc_lt_castSucc_iff.mpr (show (0:Fin 2) < 1 by decide))
  have he : oneMark = lift f1 := by simp [oneMark,step,f1]
  rw [he]
  refine (abs_sub ..).trans ((add_le_add (triple_small _ _ hx hy)
    ((abs_add_le ..).trans (add_le_add le_rfl (price_one.lift_bound _)))).trans ?_)
  norm_num [chooseR,Nat.choose]

theorem two_eq : twoMarks = lift f1 + lift f2 := by
  simp [twoMarks,oneMark,step,f1,f2]
theorem three_eq : threeMarks = lift f1 + lift f2 + lift f3 := by
  rw [threeMarks,step]
  change twoMarks + lift f3 = _
  rw [two_eq]
theorem four_eq : fourMarks = lift f1 + lift f2 + lift f3 + lift f4 := by
  rw [fourMarks,step]
  change threeMarks + lift f4 = _
  rw [three_eq]

theorem price_three : Entry f3 35 := by
  apply entry_step realizable_twoMarks.1 measurable_const (by norm_num)
  intro z _
  rw [zero_sub,abs_neg,two_eq,Pi.add_apply,Pi.add_apply]
  refine (abs_add_le ..).trans ((add_le_add le_rfl ((abs_add_le ..).trans
    (add_le_add (price_one.lift_bound _) (price_two.lift_bound _)))).trans ?_)
  norm_num [chooseR,Nat.choose]

theorem price_four : Entry f4 406 := by
  apply entry_step Projection.realizable_three.1 measurable_const (by norm_num)
  intro z _
  rw [zero_sub,abs_neg,three_eq,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply]
  refine (abs_add_le ..).trans ((add_le_add le_rfl ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add (price_one.lift_bound _)
    (price_two.lift_bound _))) (price_three.lift_bound _)))).trans ?_)
  norm_num [chooseR,Nat.choose]

def trimmed := lift (clip f1) + lift (clip f2) + lift (clip f3) + lift (clip f4)

theorem trimmed_real : Realizable trimmed :=
  ((price_one.clip_real.add price_two.clip_real).add price_three.clip_real).add price_four.clip_real

end
end AdjacentPair.Shares.Fixed
