import Tangent
import Incidence

/-! Counting the vertex link by a generic line. No spherical area formula
or topological Euler characteristic is needed. -/
noncomputable section
namespace BCC
open Real Metric Filter Topology Finset
open scoped Classical

def hit (t : Tet) (p q d : E) : ℝ := if enters t p q d then 1 else 0

def transverse (t : Tet) (p q d : E) : Prop :=
  ∀ i, t.points i ≠ p → t.points i ≠ q → delta t i d ≠ 0

private lemma strict_step {t : Tet} {p q d : E}
    (hp : p ∈ vertices t) (hq : q ∈ vertices t)
    (hg : transverse t p q d) (he : enters t p q d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < coord t i (middle p q + r • d) := by
  apply eventually_all.mpr
  intro i
  have hn := in_tet.mp (mid_mem hp hq) i
  rcases hn.eq_or_lt with hz | hpos
  · have hp' : t.points i ≠ p := by
      rintro rfl
      rw [mid_coord, coord_at, ite_eq_left rfl] at hz
      linarith [in_tet.mp (vertex_mem hq) i]
    have hq' : t.points i ≠ q := by
      rintro rfl
      rw [mid_coord, coord_at, ite_eq_left rfl] at hz
      linarith [in_tet.mp (vertex_mem hp) i]
    have hd := (he i hp' hq').lt_of_ne (hg i hp' hq').symm
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [move_coord, ← hz, zero_add]
    exact mul_pos hr hd
  · have ht : Tendsto (fun r : ℝ => coord t i (middle p q) + r * delta t i d)
        (𝓝[>] 0) (𝓝 (coord t i (middle p q))) := by
      have h : Continuous (fun r : ℝ => coord t i (middle p q) + r * delta t i d) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    filter_upwards [ht.eventually (lt_mem_nhds hpos)] with r hr
    rw [move_coord]
    exact hr

private def signAt (t : Tet) (d x : E) : Prop :=
  ∀ i, t.points i = x → 0 ≤ delta t i d

private lemma signs {t : Tet} {p d : E} (hg : ∀ i, delta t i d ≠ 0) (q : E) :
    (enters t p q d ↔ ∀ x ∈ (vertices t).erase p, x ≠ q → signAt t d x) ∧
    (enters t p q (-d) ↔ ∀ x ∈ (vertices t).erase p, x ≠ q → ¬signAt t d x) := by
  constructor
  · constructor
    · rintro h _ hx hq i rfl
      exact h i (mem_erase.mp hx).1 hq
    · intro h i hi hj
      exact h _ (mem_erase.mpr ⟨hi,vertex t i⟩) hj i rfl
  · constructor
    · intro h x hx hq he
      obtain ⟨i,rfl⟩ := mem_vertices.mp (mem_erase.mp hx).2
      have ha := h i (mem_erase.mp hx).1 hq
      rw [map_neg] at ha
      exact hg i (by linarith [he i rfl])
    · intro h i hi hj
      rw [map_neg, neg_nonneg]
      by_contra! ha
      apply h _ (mem_erase.mpr ⟨hi,vertex t i⟩) hj
      intro j hji
      rw [t.independent.injective hji]
      exact ha.le

/-- At the three incident edges, one pair of signs agrees, plus two
more exactly when all three signs agree. -/
theorem link_cell {t : Tet} {p d : E} (hp : p ∈ vertices t)
    (hg : ∀ i, delta t i d ≠ 0) :
    ∑ q ∈ (vertices t).erase p, (hit t p q d + hit t p q (-d)) =
      1 + 2 * (hit t p p d + hit t p p (-d)) := by
  have hcard : ((vertices t).erase p).card = 3 := by
    rw [card_erase_of_mem hp, card_vertices]
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hcard
  have ho : p ∉ ({x,y,z} : Finset E) := he ▸ notMem_erase _ _
  simp only [mem_insert, mem_singleton, not_or] at ho
  have hplus := fun q => (signs (p := p) hg q).1
  have hminus := fun q => (signs (p := p) hg q).2
  unfold hit
  simp_rw [hminus, hplus, he]
  simp [hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm, Ne.symm ho.1,Ne.symm ho.2.1,Ne.symm ho.2.2]
  by_cases hx : signAt t d x <;> by_cases hy : signAt t d y <;> by_cases hz : signAt t d z <;>
    norm_num [hx,hy,hz]

namespace Mesh
variable {M : Mesh} {t s : Tet} {p q d : E}

lemma fan_nonempty (hq : q ∈ M.neighbors p) : (M.fan p q).Nonempty := by
  obtain ⟨_,t,ht,h⟩ := M.mem_neighbors.mp hq
  exact ⟨t, M.mem_fan.mpr ⟨ht,h⟩⟩

lemma transverse_hit (hg : ∀ t ∈ M.fan p q, transverse t p q d)
    (hne : (M.fan p q).Nonempty) :
    ∑ t ∈ M.fan p q, hit t p q d = 1 := by
  obtain ⟨s,hs⟩ := hne
  obtain ⟨hs',hq⟩ := M.mem_fan.mp hs
  obtain ⟨hc,hp⟩ := M.mem_star.mp hs'
  obtain ⟨t,ht,hm,r,hr,h⟩ := M.step (middle p q) d
  obtain ⟨hpt,hqt⟩ := shared_mid hc ht hp hq hm
  have ht' := M.mem_star.mpr ⟨ht,hpt⟩
  have hf := M.mem_fan.mpr ⟨ht',hqt⟩
  have he : enters t p q d := by
    intro i hi hj
    have hh := in_tet.mp h i
    rw [move_coord, mid_coord, coord_off hpt hi, coord_off hqt hj] at hh
    exact nonneg_of_mul_nonneg_right (by linarith only [hh] : 0 ≤ r * delta t i d) hr
  rw [sum_eq_single_of_mem t hf, hit, ite_eq_left he]
  intro u hu hne
  rw [hit]
  apply ite_eq_right
  intro he'
  obtain ⟨hu',hqu⟩ := M.mem_fan.mp hu
  obtain ⟨hcu,hpu⟩ := M.mem_star.mp hu'
  obtain ⟨a,ha,hb⟩ := ((strict_step hpu hqu (hg u hu) he').and
    (strict_step hpt hqt (hg t hf) he)).exists
  have hu₀ := in_tet.mpr (fun i => (ha i).le)
  have ht₀ := in_tet.mpr (fun i => (hb i).le)
  apply hne
  apply M.unique u hcu t ht
  apply eq_of_subset_of_card_le _ (by rw [card_vertices, card_vertices])
  intro x hx
  obtain ⟨i,rfl⟩ := mem_vertices.mp hx
  exact shared hcu ht hu₀ ht₀ (ha i)

lemma fan_hit (hg : generic (M.star p) d) (hne : (M.fan p q).Nonempty) :
    ∑ t ∈ M.fan p q, hit t p q d = 1 :=
  transverse_hit (fun t ht i _ _ => hg t (M.mem_fan.mp ht).1 i) hne

lemma star_hit (hp : p ∈ M.sites) (hg : generic (M.star p) d) :
    ∑ t ∈ M.star p, hit t p p d = 1 := by
  have he : M.fan p p = M.star p := by
    ext t
    rw [mem_fan, and_iff_left_of_imp (fun h => (M.mem_star.mp h).2)]
  rw [← he]
  obtain ⟨s,hs,hp⟩ := hp
  exact fan_hit hg ⟨s,M.mem_fan.mpr ⟨M.mem_star.mpr ⟨hs,hp⟩,hp⟩⟩

lemma link_count (hp : p ∈ M.sites) :
    2 * (M.neighbors p).card = (M.star p).card + 4 := by
  obtain ⟨d,hd⟩ := generic_exists (M.star p)
  have e := M.through p (fun t q => hit t p q d + hit t p q (-d))
  have lhs : ∑ t ∈ M.star p, ∑ q ∈ (vertices t).erase p, (hit t p q d + hit t p q (-d)) =
      (M.star p).card + (4:ℝ) := by
    rw [sum_congr rfl (fun t ht => link_cell (M.mem_star.mp ht).2 (hd t ht)),
      sum_add_distrib, ← mul_sum, sum_add_distrib, star_hit hp hd, star_hit hp hd.neg,
      sum_const, nsmul_eq_mul]
    ring
  have rhs : ∑ q ∈ M.neighbors p, ∑ t ∈ M.fan p q, (hit t p q d + hit t p q (-d)) =
      2 * ((M.neighbors p).card:ℝ) := by
    rw [sum_eq_card_nsmul (b := (2:ℝ)) (by
      intro q hq
      rw [sum_add_distrib, fan_hit hd (fan_nonempty hq), fan_hit hd.neg (fan_nonempty hq)]
      norm_num), nsmul_eq_mul, mul_comm]
  exact_mod_cast (rhs.symm.trans (e.symm.trans lhs))

/-- Lemma 8.1 of the paper. -/
theorem vertex_counts (hb : M.BccType) (hp : p ∈ M.sites) :
    (M.star p).card = 24 ∧ (M.longs p).card = 6 ∧ (M.neighbors p \ M.longs p).card = 8 := by
  have h := link_count hp
  have hi := incidences hb p
  have sub : M.longs p ⊆ M.neighbors p := filter_subset _ _
  rw [card_sdiff_of_subset sub]
  omega

theorem at_most_six (hb : M.BccType) (p : E) : (M.longs p).card ≤ 6 := by
  by_cases hp : p ∈ M.sites
  · exact (vertex_counts hb hp).2.1.le
  have h : M.star p = ∅ := by
    ext t
    simp only [mem_star, notMem_empty, iff_false]
    exact fun h => hp ⟨t,h⟩
  simp [longs,neighbors,h]

end Mesh
end BCC
