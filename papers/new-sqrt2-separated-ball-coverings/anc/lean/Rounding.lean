import Split
import Mathlib.Analysis.Convex.Extreme

noncomputable section
namespace P6

variable {k : ℕ} [NeZero k] {g : Grid k} {x : Angles k}

def polytope (g : Grid k) : Set (Angles k) := {x | Admits g x}

structure Rounded (g : Grid k) (x : Angles k) : Prop extends Admits g x where
  half : ∀ i, Whole (2*x.1 i) ∧ Whole (2*x.2 i)
  losses : ∀ i, 0 ≤ loss x i ∧ Whole (loss x i)
  adjacent : ∀ i, ¬Whole (x.1 i) → loss x (i-1) = 0 ∧ loss x i = 0
  triples : Triple x

theorem locked_round (hx : Admits g x) (hl : Locked x) : Rounded g x := by
  have ht : Whole (∑ i, x.2 i) := ⟨_, hx.total.symm⟩
  have h := locked_triples hl ht
  exact ⟨hx, locked_half hl ht, fun i => ⟨sub_nonneg.mpr (hx.upper i), triple_loss h i⟩,
    adjacent_zero h, h⟩

theorem vertex_locked (hv : x ∈ (polytope g).extremePoints ℝ) : Locked x := by
  intro d hd
  by_contra hn
  have hx : Admits g x := hv.1
  obtain ⟨a,ha,hp,_⟩ := face_step hx hd hn
  obtain ⟨b,hb,hm,_⟩ := face_step hx hd.neg (neg_ne_zero.mpr hn)
  have he : x + a • d = x := hv.2 hp hm (open_steps ha hb)
  have hz : a • d = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact hn ((smul_eq_zero.mp hz).resolve_left ha.ne')

/-- The even-cycle case in the proof of 7.1. It suffices that every width
is nonintegral. Neither tightness nor fixed gaps are needed here. -/
theorem even_cycle (hk : 3 ≤ k) (he : Even k) (hf : ∀ i, ¬ Whole (x.1 i)) :
    x ∉ (polytope g).extremePoints ℝ :=
  fun hv => even_not_locked hk he hf (vertex_locked hv)

/-- Lemma 7.1, including the sentence immediately following the lemma.
Fin k has modular addition. Convex hull here means finite combinations. -/
theorem lemma71 (_hk : 3 ≤ k) (hx : Admits g x) :
    x ∈ convexHull ℝ {y | Rounded g y} := by
  have sub : {y | Admits g y ∧ Locked y} ⊆ {y | Rounded g y} := fun _ hy => locked_round hy.1 hy.2
  exact convexHull_mono sub (split_locked hx)

#print axioms vertex_locked
#print axioms even_direction
#print axioms even_cycle
#print axioms locked_round
#print axioms lemma71

end P6
