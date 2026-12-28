import Volume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A mesh consists of genuine full-dimensional simplices. We choose one
labelling per tetrahedron, grouping the two marked edges as 01 and 23. -/
noncomputable section
namespace BCC
open Real MeasureTheory Metric
open scoped Classical

def vertices (t : Tet) : Finset E := Finset.univ.image t.points

@[simp] lemma mem_vertices {t : Tet} {p : E} : p ∈ vertices t ↔ ∃ i, t.points i = p := by
  simp [vertices]

lemma vertex (t : Tet) (i : Fin 4) : t.points i ∈ vertices t := mem_vertices.mpr ⟨i,rfl⟩

lemma vertex_mem {t : Tet} {p : E} (hp : p ∈ vertices t) : p ∈ t.closedInterior := by
  obtain ⟨i,rfl⟩ := mem_vertices.mp hp
  exact t.point_mem_closedInterior i

lemma card_vertices (t : Tet) : (vertices t).card = 4 := by
  rw [vertices, Finset.card_image_of_injective _ t.independent.injective]
  simp

lemma different (t : Tet) {i j : Fin 4} (hij : i ≠ j) : t.points i ≠ t.points j :=
  t.independent.injective.ne hij

def marked (t : Tet) (p q : E) : Prop :=
  (p = t.points 0 ∧ q = t.points 1) ∨ (p = t.points 1 ∧ q = t.points 0) ∨
  (p = t.points 2 ∧ q = t.points 3) ∨ (p = t.points 3 ∧ q = t.points 2)

def cornerAngle (t : Tet) (p : E) : ℝ :=
  if p = t.points 0 ∨ p = t.points 1 then
    dihedral (t.points 0) (t.points 1) (t.points 2) (t.points 3)
  else dihedral (t.points 2) (t.points 3) (t.points 0) (t.points 1)

/-- No duplicate underlying simplices. The shared face is the convex hull
of the common vertices (including the empty face). -/
structure Mesh where
  cells : Set Tet
  unique : ∀ t ∈ cells, ∀ s ∈ cells, vertices t = vertices s → t = s
  face : ∀ t ∈ cells, ∀ s ∈ cells, t.closedInterior ∩ s.closedInterior ⊆
    convexHull ℝ (Set.range t.points ∩ Set.range s.points)
  covers : ∀ x : E, ∃ t ∈ cells, x ∈ t.closedInterior
  finite : ∀ (x : E) (r : ℝ), {t ∈ cells | (t.closedInterior ∩ closedBall x r).Nonempty}.Finite

namespace Mesh

variable (M : Mesh)

def patch (x : E) (r : ℝ) := (M.finite x r).toFinset
@[simp] lemma mem_patch {t : Tet} {x : E} {r : ℝ} : t ∈ M.patch x r ↔
    t ∈ M.cells ∧ (t.closedInterior ∩ closedBall x r).Nonempty := Set.Finite.mem_toFinset _

def star (p : E) := (M.patch p 0).filter (fun t => p ∈ vertices t)
@[simp] lemma mem_star {p : E} {t : Tet} :
    t ∈ M.star p ↔ t ∈ M.cells ∧ p ∈ vertices t := by
  rw [star, Finset.mem_filter, mem_patch]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,p,vertex_mem h.2,mem_closedBall_self le_rfl⟩,h.2⟩⟩

def fan (p q : E) := (M.star p).filter (fun t => q ∈ vertices t)
@[simp] lemma mem_fan {t : Tet} {p q : E} :
    t ∈ M.fan p q ↔ t ∈ M.star p ∧ q ∈ vertices t := Finset.mem_filter

def neighbors (p : E) := ((M.star p).biUnion vertices).erase p
lemma mem_neighbors {p q : E} :
    q ∈ M.neighbors p ↔ q ≠ p ∧ ∃ t ∈ M.star p, q ∈ vertices t := by
  rw [neighbors, Finset.mem_erase, Finset.mem_biUnion]

def longs (p : E) := (M.neighbors p).filter (fun q => (M.fan p q).card = 4)

/-- The local valence hypothesis. -/
def BccType : Prop :=
  ∀ t ∈ M.cells, ∀ p ∈ vertices t, ∀ q ∈ vertices t, p ≠ q →
    (M.fan p q).card = if marked t p q then 4 else 6

def Fits (μ : ℝ) : Prop := ∀ t ∈ M.cells, ∃ O, t.closedInterior ⊆ closedBall O μ

def sites : Set E := {p | ∃ t ∈ M.cells, p ∈ vertices t}
def inBall (x : E) (r : ℝ) := ((M.patch x r).biUnion vertices).filter (· ∈ closedBall x r)

lemma mem_inBall {p x : E} {r : ℝ} :
    p ∈ M.inBall x r ↔ p ∈ M.sites ∧ dist p x ≤ r := by
  rw [inBall, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨?_,?_⟩
  · rintro ⟨⟨t,ht,hp⟩,hx⟩
    exact ⟨⟨t,(M.mem_patch.mp ht).1,hp⟩,hx⟩
  · rintro ⟨⟨t,ht,hp⟩,hx⟩
    exact ⟨⟨t,M.mem_patch.mpr ⟨ht,p,vertex_mem hp,hx⟩,hp⟩,hx⟩

end Mesh
end BCC
