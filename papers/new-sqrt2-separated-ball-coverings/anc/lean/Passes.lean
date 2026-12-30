import Chart

/-! The paragraph after Proposition 7.3. Single-grid graph operations.
Return estimates are hypotheses. No verifier for program output is assumed. -/
noncomputable section
open Finset
namespace P6

def HasBad (k : ℕ) [NeZero k] (total : ℤ) (G : Graph) :=
  ∃ w : Walk k, w.InGraph G ∧ Bad total w

abbrev Returns := Bool → Node → Node → Label → ℤ

/-- Only lower bounds for returns on *bad* walks are needed. -/
def ReturnBound (k : ℕ) [NeZero k] (total : ℤ) (G : Graph) (R : Returns) :=
  ∀ w : Walk k, w.InGraph G → Bad total w → ∀ i,
    R w.side (w.node i) (w.node (i+1)) (w.arc i) ≤
      ∑ j ∈ univ.erase i, (w.arc j).cost

def Retains (k : ℕ) (G H : Graph) (R : Returns) :=
  ∀ b v u a, G b v u a → a.cost + R b v u a ≤ theta k → H b v u a

def Relaxes (G H : Graph) :=
  ∀ b v u a, G b v u a → ∃ c, c ≤ a.cost ∧ H b v u {a with cost := c}

variable {k : ℕ} [NeZero k] {total : ℤ} {G H : Graph}

theorem survive {R : Returns} (hr : ReturnBound k total G R) (hh : Retains k G H R)
    {w : Walk k} (hg : w.InGraph G) (hb : Bad total w) : w.InGraph H := by
  intro i
  apply hh _ _ _ _ (hg i)
  have h := hr w hg hb i
  have hi := sum_erase_add univ (fun j => (w.arc j).cost) (mem_univ i)
  linarith only [h, hi, hb.2.1]

theorem relax_bad (h : Relaxes G H) (hb : HasBad k total G) : HasBad k total H := by
  obtain ⟨w,hw,he,hc,hm⟩ := hb
  choose c hc' hh using fun i => h _ _ _ _ (hw i)
  refine ⟨{w with arc := fun i => {w.arc i with cost := c i}}, hh, he, ?_, hm⟩
  exact (sum_le_sum fun i _ => hc' i).trans hc

/-- An arbitrary finite sequence of passes on one grid, allowing
supergraphs and downward compression of costs at any stage. -/
inductive Passes (k : ℕ) [NeZero k] (total : ℤ) (G : Graph) : Graph → Prop where
  | start : Passes k total G G
  | relax {H H' : Graph} (prev : Passes k total G H) (h : Relaxes H H') : Passes k total G H'
  | prune {H H' : Graph} {R : Returns} (prev : Passes k total G H)
      (hr : ReturnBound k total H R) (hh : Retains k H H' R) : Passes k total G H'

theorem Passes.preserves (ps : Passes k total G H) (hb : HasBad k total G) :
    HasBad k total H := by
  induction ps with
  | start => exact hb
  | relax _ h ih => exact relax_bad h ih
  | prune _ hr hh ih =>
    obtain ⟨w,hw,hb⟩ := ih
    exact ⟨w, survive hr hh hw hb, hb⟩

theorem exhaustion {f : Fan} [NeZero f.n] {M : Marking f.n} {R : Run f.n} {X : Chart f}
    (h : R.Contains X) (hm : Required M) (hmatch : M.mark = f.marked)
    (ps : Passes f.n R.C.total (graphOf R.C M) H) (empty : ∀ b v u a, ¬H b v u a) :
    Target f.cost := by
  apply f.target_of_exhaustion M hm hmatch R.C _ _ (R.containsFan X h)
  intro w hw hb
  obtain ⟨w',hw',_⟩ := ps.preserves ⟨w,hw,hb⟩
  exact empty _ _ _ _ (hw' 0)

#print axioms survive
#print axioms exhaustion

end P6
