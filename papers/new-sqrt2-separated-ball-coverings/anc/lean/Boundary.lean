import Equality
import Packing

/-! The nonperiodic family of tetrahedra meeting a ball. The geometry
required of the family is listed in BallData. -/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace P6

namespace Patch
variable (P : Patch)

def partialFlags := univ.filter fun p : Fin P.tets × Fin 6 => P.sel (P.edge p.1 p.2) ≠ univ

theorem partial_card : P.partialFlags.card = P.boundary := by
  let v : (Σ e, ↥(P.sel e)) → ℕ := fun y => if P.sel y.1 = univ then 0 else 1
  rw [partialFlags, card_filter]
  calc
    _ = ∑ p, v (P.incidence p) := by
      apply sum_congr rfl
      rintro ⟨t,j⟩ _
      exact ite_not _ 1 0
    _ = ∑ y, v y := Equiv.sum_comp P.incidence v
    _ = P.boundary := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro e _
      by_cases h : P.sel e = univ <;> simp [v, boundaryAt, h]

end Patch

/-- Geometric interface for Theorem 2(i). The disjoint set in missed
is a tetrahedron at the same edge which was omitted from the family.
It contains both the midpoint and at least one designated endpoint. -/
structure BallData (C : Centres) (x : Space) (r : ℝ) (P : Patch) where
  region : Fin P.tets → Set Space
  meets : ∀ t, (region t ∩ Metric.closedBall x r).Nonempty
  cover : Metric.closedBall x r ⊆ ⋃ t, region t
  diameter : ∀ t, ∀ y ∈ region t, ∀ z ∈ region t, dist y z ≤ 2
  vol : ∀ t, P.V t = volume.real (region t)
  vert : Fin P.tets → Fin 4 → Space
  distinct : Function.Injective vert
  vertex : ∀ t j, vert t j ∈ C.points ∧ vert t j ∈ region t
  ends : Fin P.edges → Bool → Space
  on_edge : ∀ t j b, ∃ i, vert t i = ends (P.edge t j) b
  counted : ∀ e, P.inside e = true ↔ midpoint ℝ (ends e false) (ends e true) ∈ Metric.closedBall x r
  missed : ∀ e, P.sel e ≠ univ → ∃ U : Set Space, ends e false ∈ U ∧
    midpoint ℝ (ends e false) (ends e true) ∈ U ∧ Disjoint U (Metric.closedBall x r)
  solid : Fin P.tets → Space → ℝ
  solid_sum : ∀ t, P.Ω t = ∑ y ∈ univ.image (vert t), solid t y
  nonoverlap : ∀ y ∈ C.points, (∑ t, if y ∈ univ.image (vert t) then solid t y else 0) ≤ 4*π

namespace BallData
variable {C : Centres} {x : Space} {r : ℝ} {P : Patch} (D : BallData C x r P)

include D in
theorem complete : P.Complete := by
  intro e he
  by_contra hn
  obtain ⟨_, _, hm, hd⟩ := D.missed e hn
  exact Set.disjoint_left.mp hd hm ((D.counted e).mp he)

theorem outer (t : Fin P.tets) : D.region t ⊆ Metric.closedBall x (r+2) := by
  intro y hy
  obtain ⟨z,hz,hz'⟩ := D.meets t
  rw [Metric.mem_closedBall]
  linarith [dist_triangle y z x, D.diameter t y hy z hz, Metric.mem_closedBall.mp hz']

theorem vertex_near (t : Fin P.tets) (j : Fin 4) : D.vert t j ∈ C.nearby x (r+2) :=
  C.mem_nearby.mpr ⟨(D.vertex t j).1, Metric.mem_closedBall.mp (D.outer t (D.vertex t j).2)⟩

include D in
theorem volumes (hr : 1 ≤ r) : ball * r^3 ≤ ∑ t, P.V t := by
  have finite : volume (⋃ t, D.region t) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iUnion_subset D.outer) measure_closedBall_lt_top.ne
  rw [← volume_closed x (by linarith : 0 ≤ r)]
  simp_rw [D.vol]
  exact (measureReal_mono D.cover finite).trans (measureReal_iUnion_fintype_le D.region)

include D in
theorem solids : ∑ t, P.Ω t ≤ 4*π*C.N x (r+2) := by
  have h : ∀ t, P.Ω t =
      ∑ y ∈ C.nearby x (r+2), if y ∈ univ.image (D.vert t) then D.solid t y else 0 := by
    intro t
    rw [D.solid_sum, ← sum_filter]
    have he : (C.nearby x (r+2)).filter (fun y => y ∈ univ.image (D.vert t)) =
        univ.image (D.vert t) := by
      ext y
      rw [mem_filter, and_iff_right_iff_imp]
      intro hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact D.vertex_near t j
    rw [he]
  simp_rw [h]
  rw [sum_comm]
  apply (sum_le_sum (fun y hy => D.nonoverlap y (C.mem_nearby.mp hy).1)).trans
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact le_rfl

theorem shell_vertex (p : ↥P.partialFlags) : ∃ j, D.vert p.val.1 j ∈ C.shell x r := by
  obtain ⟨U,hU,_,hd⟩ := D.missed _ (mem_filter.mp p.property).2
  obtain ⟨j,hj⟩ := D.on_edge p.val.1 p.val.2 false
  rw [← hj] at hU
  have hn : D.vert p.val.1 j ∉ Metric.closedBall x r := Set.disjoint_left.mp hd hU
  rw [Metric.mem_closedBall, not_le] at hn
  exact ⟨j, C.mem_shell.mpr ⟨C.mem_nearby.mp (D.vertex_near _ _), hn⟩⟩

/-- Encode an incomplete incidence by one shell vertex, the four ordered
vertices in its two-neighbourhood and the local edge index. -/
abbrev Keys (C : Centres) (x : Space) (r : ℝ) :=
  Σ y : ↥(C.shell x r), (Fin 4 → ↥(C.nearby y.val 2)) × Fin 6

include D in
theorem count_partial : P.boundary ≤ Fintype.card (Keys C x r) := by
  choose j hj using D.shell_vertex
  let y (p : ↥P.partialFlags) : ↥(C.shell x r) := ⟨D.vert p.val.1 (j p), hj p⟩
  let key (p : ↥P.partialFlags) : Keys C x r :=
    ⟨y p, (fun i => ⟨D.vert p.val.1 i, C.mem_nearby.mpr ⟨(D.vertex _ _).1,
        D.diameter p.val.1 _ (D.vertex _ i).2 _ (D.vertex _ (j p)).2⟩⟩), p.val.2⟩
  let decode (u : Keys C x r) : (Fin 4 → Space) × Fin 6 := (fun i => (u.2.1 i).val, u.2.2)
  have inj : Function.Injective key := by
    intro a b e
    have he : (D.vert a.val.1, a.val.2) = (D.vert b.val.1, b.val.2) := congrArg decode e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext (D.distinct h₁) h₂)
  rw [← P.partial_card, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective key inj

theorem count_keys : Fintype.card (Keys C x r) ≤ (C.shell x r).card * (216^4 * 6) := by
  rw [Fintype.card_sigma]
  have h : ∀ y : ↥(C.shell x r),
      Fintype.card ((Fin 4 → ↥(C.nearby y.val 2)) × Fin 6) ≤ 216^4 * 6 := by
    intro y
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (C.neighbours y.val) _)
  simpa [sum_const] using sum_le_sum (s := univ) (fun y _ => h y)

end BallData

def boundaryFactor : ℝ := 512 * (216^4 * 6)

theorem boundaryFactor_pos : 0 < boundaryFactor := by unfold boundaryFactor; positivity

theorem boundary_bound {C : Centres} {x : Space} {r : ℝ} {P : Patch}
    (D : BallData C x r P) (hr : 1 ≤ r) : (P.boundary : ℝ) ≤ boundaryFactor * r^2 := by
  have h := D.count_partial.trans BallData.count_keys
  have h' : (P.boundary : ℝ) ≤ ((C.shell x r).card : ℝ) * (216^4 * 6) := by exact_mod_cast h
  apply h'.trans
  apply (mul_le_mul_of_nonneg_right (C.shell_bound x hr) (by norm_num : (0:ℝ) ≤ 216^4 * 6)).trans
  exact le_of_eq (by unfold boundaryFactor; ring)

end P6
