import Base

/-!
The active constraints of Lemma 7.1.  We count incidences of free variables
in tight rows. This avoids choosing a cut in a cyclic chain.
-/

noncomputable section
open Finset
open scoped Classical

namespace P6

abbrev Angles (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

def Whole (t : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = t

def free (t : ℝ) : ℕ := if Whole t then 0 else 1

def dev (t : ℝ) : ℝ := Int.fract t - (free t : ℝ) / 2

theorem whole_iff (t : ℝ) : Whole t ↔ Int.fract t = 0 :=
  Int.fract_eq_zero_iff.symm

theorem free_zero {t : ℝ} : free t = 0 ↔ Whole t := by simp [free]

theorem dev_fixed {t : ℝ} (h : Whole t) : dev t = 0 := by
  simp [dev, (whole_iff t).mp h, free_zero.mpr h]

theorem whole_of_dev {t : ℝ} (h : dev t = 0) : Whole (2*t) := by
  refine ⟨2 * ⌊t⌋ + (free t : ℤ), ?_⟩
  push_cast
  unfold dev at h
  linarith [Int.floor_add_fract t]

/-- An integer strictly between 0 and a natural number at most two. -/
theorem small_integer {z : ℝ} {n : ℕ} (w : Whole z) (lo : 0 < z)
    (hi : z < n) (hn : n ≤ 2) : n = 2 ∧ z = 1 := by
  obtain ⟨a, rfl⟩ := w
  have h₁ : 0 < a := by exact_mod_cast lo
  have h₂ : a < (n : ℤ) := by exact_mod_cast hi
  have ha : a = 1 := by omega
  exact ⟨by omega, by simp [ha]⟩

theorem frac_bounds (x : ℝ) :
    (free x = 0 ∧ Int.fract x = 0) ∨
    (free x = 1 ∧ 0 < Int.fract x ∧ Int.fract x < 1) := by
  by_cases h : Whole x
  · exact .inl ⟨free_zero.mpr h, (whole_iff x).mp h⟩
  · exact .inr ⟨by simp [free, h], lt_of_le_of_ne (Int.fract_nonneg x)
      (Ne.symm (mt (whole_iff x).mpr h)), Int.fract_lt_one x⟩

/-- For a tight row either all three entries are fixed, or at least two
are free. With at most two free entries, centering each free entry at
the midpoint preserves the row. -/
theorem local_count {x y z : ℝ} (eq : x + y - z = 0)
    (h : free x + free y + free z ≤ 2) :
    (free x + free y + free z = 0 ∨ free x + free y + free z = 2) ∧
    dev x + dev y - dev z = 0 := by
  by_cases hz : free x + free y + free z = 0
  · refine ⟨.inl hz, ?_⟩
    rw [dev_fixed (free_zero.mp (show free x = 0 by omega)),
        dev_fixed (free_zero.mp (show free y = 0 by omega)),
        dev_fixed (free_zero.mp (show free z = 0 by omega))]
    norm_num
  let u := Int.fract x + Int.fract y - Int.fract z + (free z : ℝ)
  have hw : Whole u := by
    refine ⟨⌊z⌋ - ⌊x⌋ - ⌊y⌋ + (free z : ℤ), ?_⟩
    push_cast
    unfold u
    linarith [Int.floor_add_fract x, Int.floor_add_fract y, Int.floor_add_fract z]
  have bounds : 0 < u ∧ u < ((free x + free y + free z : ℕ) : ℝ) := by
    unfold u
    rcases frac_bounds x with ⟨hx, ax⟩ | ⟨hx, ax, bx⟩ <;>
      rcases frac_bounds y with ⟨hy, ay⟩ | ⟨hy, ay, by'⟩ <;>
      rcases frac_bounds z with ⟨hz', az⟩ | ⟨hz', az, bz⟩ <;>
      (try omega) <;> norm_num [hx, hy, hz'] <;> constructor <;> linarith
  obtain ⟨hn, hu⟩ := small_integer hw bounds.1 bounds.2 h
  refine ⟨.inr hn, ?_⟩
  have he : (free x : ℝ) + free y + free z = 2 := by exact_mod_cast hn
  unfold u at hu
  unfold dev
  linarith

variable {k : ℕ}

def count (f : Fin k → ℝ) := ∑ i, free (f i)

theorem global_count {f : Fin k → ℝ} (h : Whole (∑ i, f i)) (hs : count f ≤ 2) :
    (count f = 0 ∨ count f = 2) ∧ ∑ i, dev (f i) = 0 := by
  have hc : ∑ i, (free (f i) : ℝ) = count f := by simp [count]
  have hsum : ∑ i, dev (f i) = ∑ i, Int.fract (f i) - (count f : ℝ) / 2 := by
    simp only [dev, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hc]
  by_cases hall : ∀ i, Whole (f i)
  · exact ⟨.inl (sum_eq_zero fun i _ => free_zero.mpr (hall i)),
      sum_eq_zero fun i _ => dev_fixed (hall i)⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hj' := (frac_bounds (f j)).resolve_left (fun p => hj (free_zero.mp p.1))
  have lo : 0 < ∑ i, Int.fract (f i) :=
    sum_pos' (fun i _ => Int.fract_nonneg _) ⟨j, mem_univ _, hj'.2.1⟩
  have hi : ∑ i, Int.fract (f i) < (count f : ℝ) := by
    rw [← hc]
    apply sum_lt_sum
    · intro i _
      rcases frac_bounds (f i) with ⟨h₁,h₂⟩ | ⟨h₁,_,h₂⟩ <;> simp [h₁, h₂, h₂.le]
    · exact ⟨j, mem_univ _, by simpa [hj'.1] using hj'.2.2⟩
  have hw : Whole (∑ i, Int.fract (f i)) := by
    obtain ⟨a, ha⟩ := h
    refine ⟨a - ∑ i, ⌊f i⌋, ?_⟩
    simp only [Int.cast_sub, Int.fract, Int.cast_sum, ha, sum_sub_distrib]
  obtain ⟨hn, hu⟩ := small_integer hw lo hi hs
  exact ⟨.inr hn, by rw [hsum, hn, hu]; norm_num⟩

variable [NeZero k]

def loss (x : Angles k) (i : Fin k) := x.1 i + x.1 (i+1) - x.2 i

def incidence (x : Angles k) (i : Fin k) :=
  free (x.1 i) + free (x.1 (i+1)) + free (x.2 i)

def active (x : Angles k) (i : Fin k) : Prop :=
  loss x i = 0 ∧ incidence x i ≠ 0

structure Motion (x d : Angles k) : Prop where
  width : ∀ i, Whole (x.1 i) → d.1 i = 0
  gap : ∀ i, Whole (x.2 i) → d.2 i = 0
  tight : ∀ i, loss x i = 0 → loss d i = 0
  total : ∑ i, d.2 i = 0

def Locked (x : Angles k) := ∀ d, Motion x d → d = 0

def rows (x : Angles k) := univ.filter (active x)
def extra (x : Angles k) : ℕ := if count x.2 = 0 then 0 else 1
def fixed (f : Fin k → ℝ) := univ.filter fun i => Whole (f i)

omit [NeZero k] in
theorem fixed_count (f : Fin k → ℝ) : (fixed f).card + count f = k := by
  have h : count f = (univ.filter fun i => ¬ Whole (f i)).card := by
    simpa [count, free] using (sum_boole (R := ℕ) (fun i => ¬ Whole (f i)) univ)
  rw [h]
  simpa [fixed] using card_filter_add_card_filter_not (s := univ) (fun i => Whole (f i))

/-- At most one additional independent equation comes from the sum of gaps.
If every gap is fixed, even this equation is redundant. -/
theorem rank_bound {x : Angles k} (hx : Locked x) :
    count x.1 + count x.2 ≤ (rows x).card + extra x := by
  let L : Angles k →ₗ[ℝ] ((fixed x.1 → ℝ) × (fixed x.2 → ℝ) ×
      (rows x → ℝ) × (Fin (extra x) → ℝ)) :=
    { toFun := fun d => (fun i => d.1 i, fun i => d.2 i, fun i => loss d i, fun _ => ∑ i, d.2 i)
      map_add' := by
        intro d e
        ext i <;> simp [loss, sum_add_distrib]; ring
      map_smul' := by
        intro r d
        ext i <;> simp [loss, mul_sum]; ring }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    have hw : ∀ i, Whole (x.1 i) → d.1 i = 0 := fun i hi =>
      congrFun (congrArg Prod.fst hd) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hg : ∀ i, Whole (x.2 i) → d.2 i = 0 := fun i hi =>
      congrFun (congrArg (fun p => p.2.1) hd) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    apply hx
    refine ⟨hw, hg, ?_, ?_⟩
    · intro i hi
      by_cases hz : incidence x i = 0
      · unfold incidence at hz
        unfold loss
        rw [hw i (free_zero.mp (by omega)), hw (i+1) (free_zero.mp (by omega)),
            hg i (free_zero.mp (by omega))]
        norm_num
      · exact congrFun (congrArg (fun p => p.2.2.1) hd)
          ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hz⟩⟩
    · by_cases hzero : count x.2 = 0
      · apply sum_eq_zero
        intro i hi
        have := single_le_sum (f := fun j => free (x.2 j)) (fun j _ => Nat.zero_le _) hi
        unfold count at hzero
        exact hg i (free_zero.mp (by omega))
      · exact congrFun (congrArg (fun p => p.2.2.2) hd) ⟨0, by simp [extra, hzero]⟩
  have ht := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Angles, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_coe] at ht
  have := fixed_count x.1
  have := fixed_count x.2
  omega

end P6
