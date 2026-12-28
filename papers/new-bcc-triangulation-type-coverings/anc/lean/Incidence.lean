import Mesh

/-! Finite double counts at a site. -/
noncomputable section
namespace BCC
open Real Finset
open scoped Classical

lemma interchange {I J : Type*} (s : Finset I) (t : Finset J)
    (f : I → Finset J) (g : J → Finset I) (w : I → J → ℝ)
    (h : ∀ i j, (i ∈ s ∧ j ∈ f i) ↔ (j ∈ t ∧ i ∈ g j)) :
    ∑ i ∈ s, ∑ j ∈ f i, w i j = ∑ j ∈ t, ∑ i ∈ g j, w i j := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if i ∈ g j then w i j else 0 := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [← sum_filter]
      congr 1
      ext j
      rw [mem_filter, ← h, and_iff_right hi]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun j hj => ?_)
      rw [← sum_filter]
      congr 1
      ext i
      rw [mem_filter, and_iff_right_of_imp (fun hi => ((h i j).mpr ⟨hj,hi⟩).1)]

namespace Mesh
variable {M : Mesh} {p q : E} {t : Tet}

lemma degree (hb : M.BccType) (hq : q ∈ M.neighbors p) :
    (M.fan p q).card = 4 ∨ (M.fan p q).card = 6 := by
  obtain ⟨hne,t,ht,hqt⟩ := M.mem_neighbors.mp hq
  obtain ⟨hs,hpt⟩ := M.mem_star.mp ht
  rw [hb t hs p hpt q hqt (Ne.symm hne)]
  split <;> simp

lemma long_card (hq : q ∈ M.longs p) : (M.fan p q).card = 4 := (mem_filter.mp hq).2

lemma long_iff (hb : M.BccType) (ht : t ∈ M.star p) (hq : q ∈ (vertices t).erase p) :
    q ∈ M.longs p ↔ marked t p q := by
  obtain ⟨hne,hqt⟩ := mem_erase.mp hq
  have hn : q ∈ M.neighbors p := M.mem_neighbors.mpr ⟨hne,t,ht,hqt⟩
  obtain ⟨hs,hpt⟩ := M.mem_star.mp ht
  rw [longs, mem_filter, and_iff_right hn, hb t hs p hpt q hqt (Ne.symm hne)]
  split <;> simp_all

lemma lone_long (hb : M.BccType) (ht : t ∈ M.star p) :
    (((vertices t).erase p) ∩ M.longs p).card = 1 := by
  have he : ((vertices t).erase p) ∩ M.longs p =
      ((vertices t).erase p).filter (marked t p) := by
    ext q
    rw [mem_inter, mem_filter]
    exact and_congr_right fun hq => long_iff hb ht hq
  rw [he]
  obtain ⟨i,rfl⟩ := mem_vertices.mp (M.mem_star.mp ht).2
  apply card_eq_one.mpr
  have inj := t.independent.injective
  refine ⟨t.points (![1,0,3,2] i), ?_⟩
  ext q
  fin_cases i <;> norm_num [marked, inj.eq_iff] <;> rintro rfl <;>
    exact ⟨different _ (by decide),⟨_,rfl⟩⟩

lemma through (M : Mesh) (p : E) (w : Tet → E → ℝ) :
    ∑ t ∈ M.star p, ∑ q ∈ (vertices t).erase p, w t q =
    ∑ q ∈ M.neighbors p, ∑ t ∈ M.fan p q, w t q := by
  apply interchange
  intro t q
  rw [mem_erase, mem_fan, mem_neighbors]
  exact ⟨fun h => ⟨⟨h.2.1,t,h.1,h.2.2⟩,h.1,h.2.2⟩,
    fun h => ⟨h.2.1,h.1.1,h.2.2⟩⟩

lemma through_long (hb : M.BccType) (p : E) (w : Tet → ℝ) :
    ∑ t ∈ M.star p, w t = ∑ q ∈ M.longs p, ∑ t ∈ M.fan p q, w t := by
  calc
    _ = ∑ t ∈ M.star p, ∑ _ ∈ ((vertices t).erase p ∩ M.longs p), w t := by
      refine sum_congr rfl (fun t ht => ?_)
      rw [sum_const, lone_long hb ht, one_smul]
    _ = _ := by
      apply interchange _ _ _ _ (fun t _ => w t)
      intro t q
      rw [mem_inter, mem_erase, mem_fan]
      refine ⟨fun h => ⟨h.2.2,h.1,h.2.1.2⟩, fun h => ⟨h.2.1,⟨?_,h.2.2⟩,h.1⟩⟩
      exact (M.mem_neighbors.mp (mem_filter.mp h.1).1).1

lemma incidences (hb : M.BccType) (p : E) :
    (M.star p).card = 4 * (M.longs p).card ∧
    3 * (M.star p).card + 2 * (M.longs p).card = 6 * (M.neighbors p).card := by
  have h₁ := through_long hb p (fun _ => 1)
  have h₂ := M.through p (fun _ _ => 1)
  have h₃ : ∑ q ∈ M.longs p, ((M.fan p q).card : ℝ) = (M.longs p).card * (4:ℝ) := by
    rw [sum_eq_card_nsmul (b := (4:ℝ)) (by intro q hq; rw [long_card hq]; norm_num), nsmul_eq_mul]
  have h₄ : ∑ q ∈ M.neighbors p, ((M.fan p q).card : ℝ) =
      (M.neighbors p).card * (6:ℝ) - (M.longs p).card * 2 := by
    calc
      _ = ∑ q ∈ M.neighbors p, (6 - (if (M.fan p q).card = 4 then (1:ℝ) else 0) * 2) := by
        refine sum_congr rfl (fun q hq => ?_)
        rcases degree hb hq with h | h <;> norm_num [h]
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole]; rfl
  have h₅ : ∑ t ∈ M.star p, (((vertices t).erase p).card : ℝ) = (M.star p).card * (3:ℝ) := by
    rw [sum_eq_card_nsmul (b := (3:ℝ)) (by
      intro t ht
      rw [card_erase_of_mem (M.mem_star.mp ht).2, card_vertices]
      norm_num), nsmul_eq_mul]
  simp only [sum_const, nsmul_eq_mul, mul_one] at h₁ h₂
  rw [h₃] at h₁
  rw [h₅,h₄] at h₂
  have e : 3 * (M.star p).card + 2 * (M.longs p).card = 6 * (M.neighbors p).card := by
    exact_mod_cast (show 3 * ((M.star p).card:ℝ) + 2 * (M.longs p).card =
      6 * (M.neighbors p).card by linarith only [h₂])
  exact ⟨by rw [mul_comm]; exact_mod_cast h₁, e⟩

end Mesh
end BCC
