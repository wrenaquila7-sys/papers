import Rounding
import Corner
import Endpoints

/-! The rounded state is shared around the entire cycle. There is one
height choice per vertex (some i) and one axis choice (none). -/
noncomputable section
open Finset
namespace P6

def unitCoord (a : ℤ) (t : ℝ) := 2 * (t - a) - 1

theorem unit_bounds {a : ℤ} {t : ℝ} (ht : (a : ℝ) ≤ t ∧ t ≤ (a : ℝ) + 1) :
    -1 ≤ unitCoord a t ∧ unitCoord a t ≤ 1 := by
  unfold unitCoord
  constructor <;> linarith

variable {k : ℕ} [NeZero k]
abbrev Aux (k : ℕ) := Option (Fin k)
abbrev Choices (k : ℕ) := Aux k → Bool
def sample (u : Choices k) (l : Aux k) := endpoint (u l)

def cell (g : Grid k) (i : Fin k) (x : Angles k) (r : Aux k → ℝ) : Point :=
  ![unitCoord (g.β i) (x.2 i), unitCoord (g.α i) (x.1 i), r (some i),
    unitCoord (g.α (i+1)) (x.1 (i+1)), r (some (i+1)), r none]

variable {g : Grid k} {x : Angles k} {r : Aux k → ℝ}

theorem in_cell (hx : Admits g x) (hr : InBox r) (i : Fin k) : cube (cell g i x r) := by
  intro j
  fin_cases j
  exacts [unit_bounds (hx.gap i), unit_bounds (hx.width i), hr (some i),
    unit_bounds (hx.width (i+1)), hr (some (i+1)), hr none]

theorem angle_law (hk : 3 ≤ k) (hx : Admits g x) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Law Ω) (X : Ω → Angles k),
      (∀ ω, Rounded g (X ω)) ∧ (∀ i, p.mean (fun ω => (X ω).1 i) = x.1 i) ∧
        ∀ i, p.mean (fun ω => (X ω).2 i) = x.2 i := by
  obtain ⟨Ω, fin, w, X, hw, hw', hs, ht⟩ := mem_convexHull_iff_exists_fintype.mp (lemma71 hk hx)
  refine ⟨Ω, fin, ⟨w,hw,hw'⟩, X, hs, ?_, ?_⟩
  · intro i
    have he := congrFun (congrArg Prod.fst ht) i
    rw [Prod.fst_sum] at he
    exact (Finset.sum_apply (M := fun _ : Fin k => ℝ) i univ
      (fun u => (w u • X u).1)).symm.trans he
  · intro i
    have he := congrFun (congrArg Prod.snd ht) i
    rw [Prod.snd_sum] at he
    exact (Finset.sum_apply (M := fun _ : Fin k => ℝ) i univ
      (fun u => (w u • X u).2)).symm.trans he

def slot (i : Fin k) (j : J) : Aux k :=
  if j = 2 then some i else if j = 4 then some (i+1) else none

theorem slot_ne (hk : 3 ≤ k) (i : Fin k) {j l : J}
    (hj : ¬angular j) (hl : ¬angular l) (hlt : j < l) : slot i j ≠ slot i l := by
  have hn : (1 : Fin k) ≠ 0 := by
    intro h
    have h' : 1 % k = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have hii : i ≠ i+1 := (add_ne_left.mpr hn).symm
  have other : ∀ m : J, ¬angular m → m = 2 ∨ m = 4 ∨ m = 5 := by
    intro m hm
    fin_cases m <;> simp [angular] at hm ⊢
  rcases other j hj with rfl | rfl | rfl <;>
    rcases other l hl with rfl | rfl | rfl <;> (try exact (absurd hlt (by decide))) <;> simp [slot, hii]

theorem nonangular_cell (g : Grid k) (i : Fin k) (x : Angles k) (r : Aux k → ℝ)
    {j : J} (hj : ¬angular j) : cell g i x r j = r (slot i j) := by
  fin_cases j <;> simp [cell, slot, angular] at hj ⊢

theorem angular_cell (g : Grid k) (i : Fin k) (x : Angles k) (r v : Aux k → ℝ)
    {j : J} (hj : angular j) : cell g i x r j = cell g i x v j := by
  rcases hj with rfl | rfl | rfl <;> rfl

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {X : Ω → Angles k}

theorem cell_mean (g : Grid k) (i : Fin k) (r : Aux k → ℝ)
    (hw : ∀ j, p.mean (fun ω => (X ω).1 j) = x.1 j)
    (ht : ∀ j, p.mean (fun ω => (X ω).2 j) = x.2 j) (j : J) :
    p.mean (fun ω => cell g i (X ω) r j) = cell g i x r j := by
  by_cases h : angular j
  · rcases h with rfl | rfl | rfl <;>
      simp [cell, unitCoord, p.sub, p.const, p.mul, hw, ht]
  · simp_rw [nonangular_cell _ _ _ _ h, p.const]

/-- The mixed moments in 7.2 follow from the actual product distribution.
No choice is made separately for the two occurrences of a shared height. -/
theorem joint_moments (hk : 3 ≤ k) (g : Grid k) (i : Fin k) (hr : InBox r)
    (hw : ∀ j, p.mean (fun ω => (X ω).1 j) = x.1 j)
    (ht : ∀ j, p.mean (fun ω => (X ω).2 j) = x.2 j) :
    Moments (p.prod (ends hr)) (fun v => cell g i (X v.1) (sample v.2)) (cell g i x r) := by
  have ha := cell_mean g i r hw ht
  constructor
  · intro j
    by_cases hj : angular j
    · simp_rw [angular_cell g i _ (sample _) r hj]
      exact (p.left (ends hr) (fun ω => cell g i (X ω) r j)).trans (ha j)
    · simp_rw [nonangular_cell g i _ _ hj, sample]
      exact (p.right (ends hr) (fun u => endpoint (u (slot i j)))).trans (ends_mean hr _)
  · intro j l h
    by_cases hj : angular j
    · have hl : ¬angular l := fun hl => h.2 ⟨hj, hl⟩
      simp_rw [angular_cell g i _ (sample _) r hj, nonangular_cell g i _ _ hl, sample]
      rw [p.independent (ends hr) (fun ω => cell g i (X ω) r j) (fun u => endpoint (u (slot i l))),
        ha, ends_mean]
    · by_cases hl : angular l
      · simp_rw [angular_cell g i _ (sample _) r hl, nonangular_cell g i _ _ hj, sample]
        rw [show (fun v : Ω × Choices k => endpoint (v.2 (slot i j)) * cell g i (X v.1) r l) =
          (fun v => cell g i (X v.1) r l * endpoint (v.2 (slot i j))) from funext fun _ => mul_comm _ _]
        rw [p.independent (ends hr) (fun ω => cell g i (X ω) r l) (fun u => endpoint (u (slot i j))),
          ha, ends_mean, mul_comm]
      · simp_rw [nonangular_cell g i _ _ hj, nonangular_cell g i _ _ hl, sample]
        exact (p.right (ends hr) (fun u => endpoint (u (slot i j)) * endpoint (u (slot i l)))).trans
          (ends_mixed hr (slot_ne hk i hj hl h.1))

end P6
