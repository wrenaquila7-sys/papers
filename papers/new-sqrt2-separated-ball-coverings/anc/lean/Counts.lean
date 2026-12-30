import Cover

/-! Verify the two counts in the defect term against literal finite
sets of edges and of incidences. This also handles quotient multiplicity. -/
noncomputable section
open Finset
open scoped Classical
namespace P6.Patch
variable (P : Patch)

def countedFives :=
  univ.filter fun e => P.inside e = true ∧ (P.fan e).n = 5

def countedPairs := univ.filter fun p : Fin P.tets × Fin 6 =>
  P.inside (P.edge p.1 p.2) = true ∧
  ((P.fan (P.edge p.1 p.2)).n = 4 ∨ (P.fan (P.edge p.1 p.2)).n = 6) ∧ P.Marked p.1

theorem five_count : P.countedFives.card = P.e₅ := by
  rw [countedFives, card_filter]
  rfl

theorem pair_count (h : P.Facts) (hf : P.Complete) : P.countedPairs.card = P.pairs := by
  let v : (Σ e, ↥(P.sel e)) → ℕ := fun y =>
    if P.inside y.1 = true ∧ ((P.fan y.1).n = 4 ∨ (P.fan y.1).n = 6) then
      (if (P.fan y.1).marked y.2.val then 1 else 0)
    else 0
  rw [countedPairs, card_filter]
  calc
    _ = ∑ p, v (P.incidence p) := by
      apply sum_congr rfl
      rintro ⟨t,j⟩ _
      have ha := h.actual t j
      unfold edge at ha
      simp only [edge, v, ha]
      by_cases ht : P.Marked t <;> simp [ht]
    _ = ∑ y, v y := Equiv.sum_comp P.incidence v
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro e _
      by_cases he : P.inside e = true ∧ ((P.fan e).n = 4 ∨ (P.fan e).n = 6)
      · simp only [v, pairsAt, he, true_and, ↓reduceIte]
        have hg := sum_attach (P.sel e) (fun i => if (P.fan e).marked i then 1 else 0 : _ → ℕ)
        exact hg.trans (by rw [hf e he.1, Fan.q, card_filter])
      · simp only [v, pairsAt, he, ↓reduceIte, sum_const_zero]

end P6.Patch
