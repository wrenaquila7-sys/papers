import Mesh
import Mathlib.Algebra.Module.Submodule.Union

/-! Barycentric coordinates let us move a small distance in a prescribed
direction from a vertex or from the midpoint of an edge. -/
noncomputable section
namespace BCC
open Affine Real Metric Filter Topology
open scoped Classical

def basis (t : Tet) : AffineBasis (Fin 4) ℝ E :=
  ⟨t.points, t.independent, t.affineSpan_eq_top finrank_euclideanSpace_fin⟩

def coord (t : Tet) (i : Fin 4) := (basis t).coord i
def delta (t : Tet) (i : Fin 4) := (coord t i).linear

theorem coord_at (t : Tet) (i j : Fin 4) :
    coord t i (t.points j) = if i = j then 1 else 0 := (basis t).coord_apply i j

theorem coord_off {t : Tet} {i : Fin 4} {p : E} (hp : p ∈ vertices t)
    (hi : t.points i ≠ p) : coord t i p = 0 := by
  obtain ⟨j,rfl⟩ := mem_vertices.mp hp
  exact (coord_at t i j).trans (ite_eq_right (fun h => hi (congrArg t.points h)))

theorem delta_sub (t : Tet) (i : Fin 4) (p q : E) :
    delta t i (p-q) = coord t i p - coord t i q :=
  (coord t i).linear_apply_vsub p q

theorem delta_expand (t : Tet) (p d : E) :
    ∑ i, delta t i d • (t.points i - p) = d := by
  have h (i : Fin 4) : delta t i d = coord t i d - coord t i 0 := by
    simpa only [sub_zero] using delta_sub t i d 0
  have e (x : E) : ∑ i, coord t i x • (t.points i - p) = x - p := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, show ∑ i, coord t i x = 1 from
      (basis t).sum_coord_apply_eq_one _, one_smul]
    exact congrArg (· - p) ((basis t).linear_combination_coord_eq_self x)
  simp_rw [h, sub_smul]
  rw [Finset.sum_sub_distrib, e, e]
  abel

theorem move_coord (t : Tet) (i : Fin 4) (x d : E) (r : ℝ) :
    coord t i (x + r • d) = coord t i x + r * delta t i d := by
  have h := delta_sub t i (x+r • d) x
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
  linarith

theorem in_tet {t : Tet} {x : E} :
    x ∈ t.closedInterior ↔ ∀ i, 0 ≤ coord t i x := by
  have he : ∑ i, coord t i x = 1 := (basis t).sum_coord_apply_eq_one x
  have h₀ := Simplex.affineCombination_mem_closedInterior_iff (s := t) he
  rw [show (Finset.univ.affineCombination ℝ t.points fun i => coord t i x) = x from
    (basis t).affineCombination_coord_eq_self x] at h₀
  exact h₀.trans ⟨fun h i => (h i).1, fun h i => ⟨h i, he ▸
    (Finset.single_le_sum (f := fun j => coord t j x) (s := Finset.univ)
      (fun j _ => h j) (Finset.mem_univ i))⟩⟩

def middle (p q : E) := p + (1/2:ℝ) • (q-p)

theorem mid_coord (t : Tet) (i : Fin 4) (p q : E) :
    coord t i (middle p q) = (coord t i p + coord t i q)/2 := by
  rw [middle, move_coord, delta_sub]
  ring

theorem mid_mem {t : Tet} {p q : E} (hp : p ∈ vertices t) (hq : q ∈ vertices t) :
    middle p q ∈ t.closedInterior := by
  apply in_tet.mpr
  intro i
  rw [mid_coord]
  exact div_nonneg (add_nonneg (in_tet.mp (vertex_mem hp) i) (in_tet.mp (vertex_mem hq) i))
    (by norm_num)

def enters (t : Tet) (p q d : E) : Prop :=
  ∀ i, t.points i ≠ p → t.points i ≠ q → 0 ≤ delta t i d

def generic (S : Finset Tet) (d : E) : Prop := ∀ t ∈ S, ∀ i, delta t i d ≠ 0

theorem generic_exists (S : Finset Tet) : ∃ d, generic S d := by
  let f : (↥S × Fin 4) → Module.Dual ℝ E := fun a => delta a.1.val a.2
  have hn : ∀ i, ∃ x, f i x ≠ 0 := by
    rintro ⟨⟨t,ht⟩,i⟩
    obtain ⟨j,hj⟩ := exists_ne i
    use t.points i - t.points j
    change delta t i (t.points i - t.points j) ≠ 0
    rw [delta_sub, coord_at, coord_at, ite_eq_left rfl, ite_eq_right hj.symm]
    norm_num
  obtain ⟨d,hd⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hn
  exact ⟨d, fun t ht i => hd (⟨t,ht⟩,i)⟩

lemma generic.neg {S : Finset Tet} {d : E} (h : generic S d) : generic S (-d) :=
  fun t ht i => by rw [map_neg]; exact neg_ne_zero.mpr (h t ht i)

namespace Mesh
variable {M : Mesh} {t s : Tet} {p q d x : E}

lemma shared (ht : t ∈ M.cells) (hs : s ∈ M.cells)
    (hx : x ∈ t.closedInterior) (hy : x ∈ s.closedInterior) {i : Fin 4}
    (hi : 0 < coord t i x) : t.points i ∈ vertices s := by
  by_contra hn
  have hh := M.face t ht s hs ⟨hx,hy⟩
  have h : Set.range t.points ∩ Set.range s.points ⊆ (coord t i) ⁻¹' {0} := by
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    exact coord_off (vertex t j) (fun e => hn (e.symm ▸ mem_vertices.mpr hj))
  have he : coord t i x = 0 :=
    convexHull_min h (Convex.affine_preimage _ (convex_singleton _)) hh
  exact hi.ne' he

lemma shared_mid (ht : t ∈ M.cells) (hs : s ∈ M.cells)
    (hp : p ∈ vertices t) (hq : q ∈ vertices t) (h : middle p q ∈ s.closedInterior) :
    p ∈ vertices s ∧ q ∈ vertices s := by
  obtain ⟨i,rfl⟩ := mem_vertices.mp hp
  obtain ⟨j,rfl⟩ := mem_vertices.mp hq
  have e := mid_mem (vertex t i) (vertex t j)
  constructor
  · apply shared ht hs e h
    rw [mid_coord, coord_at, ite_eq_left rfl]
    linarith [in_tet.mp (vertex_mem (vertex t j)) i]
  · apply shared ht hs e h
    rw [mid_coord, coord_at t j j, ite_eq_left rfl]
    linarith [in_tet.mp (vertex_mem (vertex t i)) j]

/-- Local finiteness and closedness give an entire small step, with its
starting point, inside some common tetrahedron. -/
lemma step (M : Mesh) (x d : E) :
    ∃ t ∈ M.cells, x ∈ t.closedInterior ∧ ∃ r : ℝ, 0 < r ∧ x+r • d ∈ t.closedInterior := by
  have he : ∀ᶠ y in 𝓝 x, ∀ t ∈ M.patch x 1, y ∈ t.closedInterior → x ∈ t.closedInterior := by
    apply (eventually_all_finset _).mpr
    intro t _
    by_cases h : x ∈ t.closedInterior
    · exact Eventually.of_forall fun _ _ => h
    · exact (show ∀ᶠ y in 𝓝 x, y ∈ t.closedInteriorᶜ from
        t.isClosed_closedInterior.isOpen_compl.mem_nhds h).mono fun _ hy h' => (hy h').elim
  have hball : ∀ᶠ y in 𝓝 x, y ∈ closedBall x 1 := closedBall_mem_nhds _ zero_lt_one
  have ht : Tendsto (fun r : ℝ => x+r • d) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun r : ℝ => x+r • d) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨r,⟨hr,hmem⟩,hpos⟩ := ((ht.eventually (he.and hball)).and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  obtain ⟨t,ht',hy⟩ := M.covers (x+r • d)
  exact ⟨t,ht',hr t (M.mem_patch.mpr ⟨ht',_,hy,hmem⟩) hy,r,hpos,hy⟩

end Mesh
end BCC
