import States

/-! Section 7, the graph of rounded states. We use a cyclic list of nodes
and arc labels. The endpoints of arc i are definitionally node i and
node (i+1), with the same Bool endpoint of the axis for every arc. -/
noncomputable section
open Finset
namespace P6

abbrev Spokes := Bool × Bool

structure Marking (k : ℕ) where
  axis : Bool
  spoke : Fin k → Spokes
  rim : Fin k → Bool

def markedBy (a : Bool) (v w : Spokes) (r : Bool) : Bool :=
  a || v.1 || v.2 || w.1 || w.2 || r

variable {k : ℕ} [NeZero k]

def Marking.mark (M : Marking k) (i : Fin k) :=
  markedBy M.axis (M.spoke i) (M.spoke (i+1)) (M.rim i)

def Required (M : Marking k) : Prop :=
  (k = 5 ∧ M.axis = true) ∨ ((k = 4 ∨ k = 6) ∧ M.axis = false ∧ ∃ i, M.mark i = true)

def theta (k : ℕ) : ℤ := if k = 5 then 209 else 0

def Target (c : Fin k → ℝ) := (theta k : ℝ) + 1 ≤ scale * ∑ i, c i

structure Node where
  I : ℤ
  height : ℤ
  spoke : Spokes

structure Label where
  E : ℤ
  cost : ℤ
  mark : Bool

structure Walk (k : ℕ) where
  side : Bool
  node : Fin k → Node
  arc : Fin k → Label

def Bad (total : ℤ) (w : Walk k) : Prop :=
  (∑ i, (w.node i).I) - (∑ i, (w.arc i).E) = total ∧
  (∑ i, (w.arc i).cost) ≤ theta k ∧
  (k = 4 ∨ k = 6 → ∃ i, (w.arc i).mark = true)

/-- A grid and the cell cost data for the given fan and marking. Each
height cell has integer lower endpoint z₀. A contains the chosen models
and alternatives for the spoke pair and the relevant marking case. -/
structure Cells (k : ℕ) extends Grid k where
  z₀ : Fin k → ℤ
  A : Fin k → CellExpr
  signs : Fin k → Point → J → Bool

def heightEnd (z : ℤ) (b : Bool) : ℤ := if b then z+1 else z

def walkOf (C : Cells k) (M : Marking k) (x : Angles k) (u : Choices k) : Walk k where
  side := u none
  node i := ⟨⌊2*x.1 i⌋, heightEnd (C.z₀ i) (u (some i)), M.spoke i⟩
  arc i := ⟨⌊loss x i⌋, stateCost (C.A i) (C.signs i) (cell C.toGrid i x (sample u)), M.mark i⟩

def FromCells (C : Cells k) (M : Marking k) (w : Walk k) : Prop :=
  ∃ x u, Rounded C.toGrid x ∧ w = walkOf C M x u

/-- A graph can keep additional arcs. The relation specifies a side, two
nodes and the label, so parallel arcs with different mark bits are allowed. -/
abbrev Graph := Bool → Node → Node → Label → Prop

def Walk.InGraph (w : Walk k) (G : Graph) : Prop :=
  ∀ i, G w.side (w.node i) (w.node (i+1)) (w.arc i)

theorem Whole.cast_floor {t : ℝ} (h : Whole t) : (⌊t⌋ : ℝ) = t := by
  obtain ⟨z, rfl⟩ := h
  rw [Int.floor_intCast]

/-- A local arc is defined entirely by its own cell, two adjacent
nodes, one axis side, a gap index and two height choices. No global
cycle conditions are imposed when generating an arc. -/
def LocalArc (C : Cells k) (M : Marking k) (i : Fin k) (b : Bool) (v w : Node) (a : Label) : Prop :=
  ∃ (η η' τ : ℝ) (z z' : Bool),
    let s : Point := ![unitCoord (C.β i) τ, unitCoord (C.α i) η, endpoint z,
      unitCoord (C.α (i+1)) η', endpoint z', endpoint b]
    (v.I : ℝ) = 2*η ∧ (w.I : ℝ) = 2*η' ∧ Whole (2*τ) ∧
    v.height = heightEnd (C.z₀ i) z ∧ w.height = heightEnd (C.z₀ (i+1)) z' ∧
    v.spoke = M.spoke i ∧ w.spoke = M.spoke (i+1) ∧
    Discrete s ∧ (midCount s = 0 ∨ midCount s = 2 ∧ a.E = 0) ∧
    (a.E : ℝ) = η + η' - τ ∧ 0 ≤ a.E ∧ a.cost = stateCost (C.A i) (C.signs i) s ∧
    a.mark = markedBy M.axis v.spoke w.spoke (M.rim i)

def graphOf (C : Cells k) (M : Marking k) : Graph :=
  fun b v w a => ∃ i, LocalArc C M i b v w a

theorem realized_arc {C : Cells k} {M : Marking k} {w : Walk k} (hw : FromCells C M w)
    (i : Fin k) : LocalArc C M i w.side (w.node i) (w.node (i+1)) (w.arc i) := by
  obtain ⟨x,u,hx,rfl⟩ := hw
  obtain ⟨hd,hm⟩ := rounded_cell hx u i
  have he := (hx.losses i).2.cast_floor
  refine ⟨x.1 i, x.1 (i+1), x.2 i, u (some i), u (some (i+1)),
    (hx.half i).1.cast_floor, (hx.half (i+1)).1.cast_floor, (hx.half i).2,
    rfl, rfl, rfl, rfl, hd, ?_, he, ?_, rfl, rfl⟩
  · exact hm.imp_right fun h => ⟨h.1, by change ⌊loss x i⌋ = 0; rw [h.2, Int.floor_zero]⟩
  · exact Int.floor_nonneg.mpr (hx.losses i).1

theorem in_graph {C : Cells k} {M : Marking k} {w : Walk k} (hw : FromCells C M w) :
    w.InGraph (graphOf C M) := fun i => ⟨i, realized_arc hw i⟩

/-- The walk identity before imposing the prescribed gap total. -/
theorem walk_sum (C : Cells k) (M : Marking k) (x : Angles k) (u : Choices k)
    (hh : ∀ i, Whole (2*x.1 i)) (hl : ∀ i, Whole (loss x i)) :
    (((∑ i, ((walkOf C M x u).node i).I) -
      (∑ i, ((walkOf C M x u).arc i).E) : ℤ) : ℝ) = ∑ i, x.2 i := by
  have shift : ∑ i, x.1 (i+1) = ∑ i, x.1 i := Equiv.sum_comp (Equiv.addRight (1 : Fin k)) x.1
  simp only [walkOf, Int.cast_sub, Int.cast_sum, fun i => (hh i).cast_floor,
    fun i => (hl i).cast_floor]
  simp only [loss, sum_sub_distrib, sum_add_distrib, shift, ← mul_sum]
  ring

theorem walk_balance (C : Cells k) (M : Marking k) (x : Angles k) (u : Choices k)
    (h : Rounded C.toGrid x) :
    (∑ i, ((walkOf C M x u).node i).I) - (∑ i, ((walkOf C M x u).arc i).E) = C.total := by
  exact Int.cast_inj (α := ℝ) |>.mp ((walk_sum C M x u
    (fun i => (h.half i).1) (fun i => (h.losses i).2)).trans h.total)

def ContainsFan (C : Cells k) (x : Angles k) (r : Aux k → ℝ) (c : Fin k → ℝ) : Prop :=
  Admits C.toGrid x ∧ InBox r ∧ ∀ i, (C.A i).low (cell C.toGrid i x r) ≤ c i

/-- Proposition 7.3, in grid coordinates. The universal quantifier includes
every choice of the containing cells and valid lower bounds. Use total = 2N
on an ordinary grid and total = 2N-Q on the shifted degree-four grid. -/
theorem proposition73 (M : Marking k) (hm : Required M) (c : Fin k → ℝ) (hv : ¬Target c)
    (C : Cells k) (x : Angles k) (r : Aux k → ℝ) (hc : ContainsFan C x r c) :
    ∃ w : Walk k, FromCells C M w ∧ w.InGraph (graphOf C M) ∧ Bad C.total w := by
  have hk : 3 ≤ k := by rcases hm with ⟨e,_⟩ | ⟨e,_⟩ <;> omega
  obtain ⟨Ω, fin, p, X, u, hX, _, he⟩ :=
    expectation hk hc.1 hc.2.1 C.A C.signs c hc.2.2
  let cost (ω : Ω) := ∑ i, ((walkOf C M (X ω) (u ω)).arc i).cost
  obtain ⟨ω,hω⟩ := p.exists_le (fun ω => (cost ω : ℝ))
  have hlt : (cost ω : ℝ) < (theta k : ℝ)+1 :=
    lt_of_le_of_lt (hω.trans he) (lt_of_not_ge hv)
  have hlt' : cost ω < theta k + 1 := by exact_mod_cast hlt
  let w := walkOf C M (X ω) (u ω)
  have hw : FromCells C M w := ⟨_, _, hX ω, rfl⟩
  refine ⟨w, hw, in_graph hw, walk_balance C M _ _ (hX ω), Int.lt_add_one_iff.mp hlt', ?_⟩
  intro h46
  rcases hm with ⟨e,_⟩ | ⟨_,_,i,hi⟩
  · omega
  · exact ⟨i, hi⟩

#print axioms expectation
#print axioms walk_balance
#print axioms proposition73

end P6
