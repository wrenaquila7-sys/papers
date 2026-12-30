import Active

noncomputable section
open Finset
open scoped Classical
namespace P6

variable {k : ℕ} [NeZero k]

theorem incidence_bound (x : Angles k) (i : Fin k) :
    (if active x i then 2 else 0) ≤ incidence x i := by
  split
  · next ha =>
      by_contra! h
      exact ha.2 ((local_count ha.1 (le_of_lt h)).1.resolve_right (ne_of_lt h))
  · exact Nat.zero_le _

theorem sum_incidence (x : Angles k) :
    ∑ i, incidence x i = count x.1 + count x.1 + count x.2 := by
  have h : ∑ i, free (x.1 (i+1)) = count x.1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i => free (x.1 i))
  simp only [incidence, sum_add_distrib, h, count]

theorem sum_rows (x : Angles k) :
    ∑ i, (if active x i then 2 else 0 : ℕ) = 2 * (rows x).card := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rfl

/-- Counting all incidences leaves no room for an unused incidence or a
tight row with three free coordinates. -/
theorem saturation {x : Angles k} (hx : Locked x) (ht : Whole (∑ i, x.2 i)) :
    (∀ i, (if active x i then 2 else 0) = incidence x i) ∧
    ∑ i, dev (x.2 i) = 0 := by
  have hle := fun i (_ : i ∈ univ) => incidence_bound x i
  have h := sum_le_sum hle
  rw [sum_rows, sum_incidence] at h
  have rank := rank_bound hx
  unfold extra at rank
  have hb : count x.2 ≤ 2 := by split at rank <;> omega
  obtain ⟨hb',hs⟩ := global_count ht hb
  refine ⟨fun i => (sum_eq_sum_iff_of_le hle).mp ?_ i (mem_univ _), hs⟩
  rw [sum_rows, sum_incidence]
  split at rank <;> omega

/-- The three angular entries are either all integral or exactly two
are nonintegral and the row is tight. -/
def Triple (x : Angles k) : Prop :=
  ∀ i, incidence x i = 0 ∨ (incidence x i = 2 ∧ loss x i = 0)

theorem locked_triples {x : Angles k} (hx : Locked x) (ht : Whole (∑ i, x.2 i)) :
    Triple x := by
  intro i
  have h := (saturation hx ht).1 i
  split at h
  · next ha => exact .inr ⟨h.symm, ha.1⟩
  · exact .inl h.symm

/-- Simultaneously move every free coordinate away from its cell midpoint.
If this direction is zero the desired half-integrality already holds. -/
theorem locked_half {x : Angles k} (hx : Locked x) (ht : Whole (∑ i, x.2 i)) :
    ∀ i, Whole (2*x.1 i) ∧ Whole (2*x.2 i) := by
  let d : Angles k := (fun i => dev (x.1 i), fun i => dev (x.2 i))
  have hd : Motion x d := by
    refine ⟨fun _ => dev_fixed, fun _ => dev_fixed, ?_, (saturation hx ht).2⟩
    intro i hi
    have h := (saturation hx ht).1 i
    have hle : incidence x i ≤ 2 := by split at h <;> omega
    exact (local_count hi hle).2
  have dz := hx d hd
  intro i
  exact ⟨whole_of_dev (congrFun (congrArg Prod.fst dz) i),
    whole_of_dev (congrFun (congrArg Prod.snd dz) i)⟩

theorem integral_triple {x : Angles k} {i : Fin k} (h : incidence x i = 0) :
    Whole (x.1 i) ∧ Whole (x.1 (i+1)) ∧ Whole (x.2 i) := by
  unfold incidence at h
  simp only [← free_zero]
  omega

theorem triple_loss {x : Angles k} (h : Triple x) (i : Fin k) : Whole (loss x i) := by
  rcases h i with ht | ⟨_,ht⟩
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := integral_triple ht
    exact ⟨a+b-c, by simp [loss,ha,hb,hc]⟩
  · exact ⟨0, by simp [ht]⟩

theorem adjacent_zero {x : Angles k} (h : Triple x) (i : Fin k) (hi : ¬Whole (x.1 i)) :
    loss x (i-1) = 0 ∧ loss x i = 0 := by
  constructor
  · rcases h (i-1) with hz | hz
    · exact (hi (by simpa using (integral_triple hz).2.1)).elim
    · exact hz.2
  · exact ((h i).resolve_left fun hz => hi (integral_triple hz).1).2

/-- Even-cycle clause. The wraparound also changes sign because k is even.
The direction preserves *all* loss equations, even those which are slack. -/
theorem even_direction (hk : 3 ≤ k) (he : Even k) {x : Angles k}
    (hf : ∀ i, ¬Whole (x.1 i)) :
    ∃ d : Angles k, Motion x d ∧ d ≠ 0 ∧ (∀ i, d.1 i = (-1 : ℝ)^i.val) ∧ d.2 = 0 := by
  let d : Angles k := (fun i => (-1 : ℝ)^i.val, 0)
  refine ⟨d, ⟨fun i h => (hf i h).elim, fun _ _ => rfl, ?_, by simp [d]⟩, ?_, fun _ => rfl, rfl⟩
  · intro i _
    have one : (1 : Fin k).val = 1 := by
      change 1 % k = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hp : (-1 : ℝ)^(i+1).val = (-1 : ℝ)^(i.val+1) := by
      rw [Fin.val_add, one]
      rcases lt_or_eq_of_le (show i.val+1 ≤ k by omega) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [h, Nat.mod_self, pow_zero, he.neg_one_pow]
    simp [loss, d, hp, pow_succ]
  · intro eq
    have h : (-1 : ℝ)^(0 : Fin k).val = 0 := congrFun (congrArg Prod.fst eq) 0
    simp at h

theorem even_not_locked (hk : 3 ≤ k) (he : Even k) {x : Angles k}
    (hf : ∀ i, ¬Whole (x.1 i)) : ¬Locked x := by
  obtain ⟨d, hd, hn, _⟩ := even_direction hk he hf
  exact fun hl => hn (hl d hd)

end P6
