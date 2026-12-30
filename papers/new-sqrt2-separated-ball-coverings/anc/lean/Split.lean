import Vertex

/-! Finite splitting along lines, including both endpoints. -/
noncomputable section
open Finset
open scoped Classical
namespace P6

def positive {ι : Type} [Fintype ι] (f : ι → ℝ) := univ.filter fun i => 0 < f i

/-- Follow the ray up to the first new zero slack. -/
theorem first_hit {ι : Type} [Fintype ι] (s v : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, s i = 0 → v i = 0) (hn : ∃ i, v i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ s i + t * v i) ∧
      positive (fun i => s i + t * v i) ⊂ positive s := by
  let J := univ.filter fun i => v i < 0
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb,hmin⟩ := exists_min_image J (fun i => s i / -v i)
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hneg := (mem_filter.mp hb).2
  have hpos : 0 < s b := lt_of_le_of_ne (hs b)
    (fun h => hneg.ne (hz b h.symm))
  let t := s b / -v b
  have ht : 0 < t := div_pos hpos (neg_pos.mpr hneg)
  refine ⟨t, ht, ?_, ?_⟩
  · intro i
    rcases lt_or_ge (v i) 0 with hi | hi
    · have h : t * -v i ≤ s i := (le_div_iff₀ (neg_pos.mpr hi)).mp
        (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
      linarith
    · exact add_nonneg (hs i) (mul_nonneg ht.le hi)
  · have sub : positive (fun i => s i + t * v i) ⊆ positive s := by
      intro i hi
      have hi' : 0 < s i + t * v i := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hs i) ?_⟩
      intro he
      simp [hz i he.symm, ← he] at hi'
    refine (ssubset_iff_of_subset sub).mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hpos⟩, ?_⟩
    intro hb'
    have h : 0 < s b + t * v b := (mem_filter.mp hb').2
    have he : t * -v b = s b := div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
    linarith

variable {k : ℕ} [NeZero k]

structure Grid (k : ℕ) where
  α : Fin k → ℤ
  β : Fin k → ℤ
  total : ℤ

structure Admits (g : Grid k) (x : Angles k) : Prop where
  width : ∀ i, (g.α i : ℝ) ≤ x.1 i ∧ x.1 i ≤ (g.α i : ℝ) + 1
  gap : ∀ i, (g.β i : ℝ) ≤ x.2 i ∧ x.2 i ≤ (g.β i : ℝ) + 1
  upper : ∀ i, x.2 i ≤ x.1 i + x.1 (i+1)
  total : ∑ i, x.2 i = (g.total : ℝ)

def slack (g : Grid k) (x : Angles k) (j : Fin 5 × Fin k) : ℝ :=
  match j.1 with
  | 0 => x.1 j.2 - g.α j.2
  | 1 => (g.α j.2 : ℝ) + 1 - x.1 j.2
  | 2 => x.2 j.2 - g.β j.2
  | 3 => (g.β j.2 : ℝ) + 1 - x.2 j.2
  | 4 => loss x j.2

def speed (d : Angles k) (j : Fin 5 × Fin k) : ℝ :=
  match j.1 with
  | 0 => d.1 j.2
  | 1 => -d.1 j.2
  | 2 => d.2 j.2
  | 3 => -d.2 j.2
  | 4 => loss d j.2

theorem admits_iff {g : Grid k} {x : Angles k} :
    Admits g x ↔ (∀ j, 0 ≤ slack g x j) ∧ ∑ i, x.2 i = (g.total : ℝ) := by
  constructor
  · intro h
    refine ⟨?_, h.total⟩
    rintro ⟨j,i⟩
    fin_cases j
    exacts [sub_nonneg.mpr (h.width i).1, sub_nonneg.mpr (h.width i).2,
      sub_nonneg.mpr (h.gap i).1, sub_nonneg.mpr (h.gap i).2, sub_nonneg.mpr (h.upper i)]
  · rintro ⟨h, ht⟩
    exact ⟨fun i => ⟨sub_nonneg.mp (h (0,i)), sub_nonneg.mp (h (1,i))⟩,
      fun i => ⟨sub_nonneg.mp (h (2,i)), sub_nonneg.mp (h (3,i))⟩,
      fun i => sub_nonneg.mp (h (4,i)), ht⟩

theorem Motion.neg {x d : Angles k} (h : Motion x d) : Motion x (-d) := by
  refine ⟨fun i hi => by simp [h.width i hi], fun i hi => by simp [h.gap i hi], ?_, ?_⟩
  · intro i hi
    have he := h.tight i hi
    simp [loss] at he ⊢
    linarith
  · simp [sum_neg_distrib, h.total]

theorem zero_speed {g : Grid k} {x d : Angles k} (hd : Motion x d) :
    ∀ j, slack g x j = 0 → speed d j = 0 := by
  rintro ⟨j,i⟩
  fin_cases j <;> intro h
  · exact hd.width i ⟨g.α i, (sub_eq_zero.mp h).symm⟩
  · exact neg_eq_zero.mpr (hd.width i ⟨g.α i + 1, by push_cast; exact sub_eq_zero.mp h⟩)
  · exact hd.gap i ⟨g.β i, (sub_eq_zero.mp h).symm⟩
  · exact neg_eq_zero.mpr (hd.gap i ⟨g.β i + 1, by push_cast; exact sub_eq_zero.mp h⟩)
  · exact hd.tight i h

theorem speed_negative {d : Angles k} (hn : d ≠ 0) : ∃ j, speed d j < 0 := by
  by_contra! h
  apply hn
  apply Prod.ext
  · funext i
    exact le_antisymm (neg_nonneg.mp (h (1,i))) (h (0,i))
  · funext i
    exact le_antisymm (neg_nonneg.mp (h (3,i))) (h (2,i))

theorem slack_move (g : Grid k) (x d : Angles k) (t : ℝ) :
    slack g (x + t • d) = fun j => slack g x j + t * speed d j := by
  funext ⟨j,i⟩
  fin_cases j <;> simp [slack, speed, loss] <;> ring

theorem face_step {g : Grid k} {x d : Angles k} (hx : Admits g x)
    (hd : Motion x d) (hn : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Admits g (x + t • d) ∧
      positive (slack g (x + t • d)) ⊂ positive (slack g x) := by
  obtain ⟨t, ht, hpos, hsub⟩ :=
    first_hit _ _ (admits_iff.mp hx).1 (zero_speed hd) (speed_negative hn)
  refine ⟨t, ht, admits_iff.mpr ⟨by rw [slack_move]; exact hpos, ?_⟩, ?_⟩
  · simp [sum_add_distrib, ← mul_sum, hd.total, hx.total]
  · rw [slack_move]
    exact hsub

omit [NeZero k] in
theorem open_steps {x d : Angles k} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x ∈ openSegment ℝ (x + a • d) (x + b • (-d)) := by
  have hp' : 0 < a+b := add_pos ha hb
  have hs : b/(a+b) + a/(a+b) = 1 := by rw [← add_div, add_comm b a, div_self hp'.ne']
  refine ⟨_, _, div_pos hb hp', div_pos ha hp', hs, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_neg, smul_neg, smul_smul,
    add_add_add_comm, ← add_smul, hs, one_smul, show b/(a+b)*a = a/(a+b)*b by ring,
    add_neg_cancel, add_zero]

/-- Bounded-polytope step by descent in the finite set of positive slacks. -/
theorem split_locked {g : Grid k} {x : Angles k} (hx : Admits g x) :
    x ∈ convexHull ℝ {y | Admits g y ∧ Locked y} := by
  generalize hs : positive (slack g x) = S
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases h : Locked x
    · exact subset_convexHull ℝ _ (show Admits g x ∧ Locked x from ⟨hx,h⟩)
    unfold Locked at h
    push Not at h
    obtain ⟨d,hd,hn⟩ := h
    obtain ⟨a,ha,hp,hsp⟩ := face_step hx hd hn
    obtain ⟨b,hb,hm,hsm⟩ := face_step hx hd.neg (neg_ne_zero.mpr hn)
    rw [hs] at hsp hsm
    exact (convex_convexHull ℝ _).openSegment_subset (ih _ hsp hp rfl) (ih _ hsm hm rfl)
      (open_steps ha hb)

end P6
