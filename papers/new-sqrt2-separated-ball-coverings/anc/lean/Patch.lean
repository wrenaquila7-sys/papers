import Fans
import Payments

/-!
A finite patch is the family meeting a ball, or a set of periodic
representatives. The incidence equivalence records the geometric
identification, retaining multiplicity even for a quotient with loops.
-/
noncomputable section
open Finset
namespace P6

structure Patch where
  edges : ℕ
  tets : ℕ
  fan : Fin edges → Fan
  sel : (e : Fin edges) → Finset (Fin (fan e).n)
  inside : Fin edges → Bool
  incidence : (Fin tets × Fin 6) ≃ (Σ e, ↥(sel e))
  Ω : Fin tets → ℝ
  V : Fin tets → ℝ

namespace Patch
variable (P : Patch)

abbrev Weights := (e : Fin P.edges) → Fin (P.fan e).n → ℝ

def atTet (w : P.Weights) (t : Fin P.tets) (j : Fin 6) :=
  let y := P.incidence (t,j)
  w y.1 y.2.val

theorem regroup (w : P.Weights) :
    (∑ t, ∑ j, P.atTet w t j) = ∑ e, ∑ i ∈ P.sel e, w e i := by
  let v : (Σ e, ↥(P.sel e)) → ℝ := fun y => w y.1 y.2.val
  calc
    _ = ∑ x : Fin P.tets × Fin 6, v (P.incidence x) := by
      rw [Fintype.sum_prod_type]; rfl
    _ = ∑ y, v y := Equiv.sum_comp P.incidence v
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun e _ => sum_attach (P.sel e) (w e)

def payment : P.Weights := fun e => (P.fan e).pay
def Y (t : Fin P.tets) := score (P.Ω t) (P.V t)

def edge (t : Fin P.tets) (j : Fin 6) := (P.incidence (t,j)).1

def Complete := ∀ e, P.inside e = true → P.sel e = univ

def Marked (t : Fin P.tets) := ∃ j, (P.fan (P.edge t j)).n = 5

structure Facts : Prop where
  actual : ∀ t j, (P.fan (P.edge t j)).marked (P.incidence (t,j)).2.val = true ↔ P.Marked t
  byDegree : ∀ e, (P.fan e).ByDegree
  inequalities : ∀ e, (P.fan e).Inequalities
  payments : ∀ t, PaymentRule (P.Y t)
    (univ.filter fun j => (P.fan (P.edge t j)).n = 5) (P.atTet P.payment t)

def fiveAt (e : Fin P.edges) : ℕ := if P.inside e = true ∧ (P.fan e).n = 5 then 1 else 0

def pairsAt (e : Fin P.edges) : ℕ :=
  if P.inside e = true ∧ ((P.fan e).n = 4 ∨ (P.fan e).n = 6) then (P.fan e).q else 0

def boundaryAt (e : Fin P.edges) : ℕ := if P.sel e = univ then 0 else (P.sel e).card

def e₅ := ∑ e, P.fiveAt e
def pairs := ∑ e, P.pairsAt e
def boundary := ∑ e, P.boundaryAt e

def BoundaryBound (c₂ : ℝ) := ∀ e, P.sel e ≠ univ → ∀ i ∈ P.sel e, |P.payment e i| ≤ c₂

theorem edge_payment (h : P.Facts) (hfans : P.Complete) {c₂ : ℝ} (hb : P.BoundaryBound c₂) (e : Fin P.edges) :
    ∑ i ∈ P.sel e, P.payment e i ≤
      -(m * (P.fiveAt e + (P.pairsAt e : ℝ)/5)) + c₂ * P.boundaryAt e := by
  by_cases hs : P.sel e = univ
  · rw [hs]
    have hf := (P.fan e).lemma47 (h.byDegree e) (h.inequalities e)
    apply hf.trans
    have hb' : P.boundaryAt e = 0 := by simp [boundaryAt, hs]
    rw [hb', Nat.cast_zero, mul_zero, add_zero]
    by_cases hi : P.inside e = true
    · simp only [fiveAt, pairsAt, Fan.charge, hi, true_and]
      by_cases h5 : (P.fan e).n = 5
      · simp [h5]
      · split_ifs <;> push_cast <;> exact le_of_eq (by ring)
    · simpa [fiveAt, pairsAt, hi] using (P.fan e).charge_nonneg
  · have hi : ¬ P.inside e = true := fun h => hs (hfans e h)
    have hle := sum_le_sum (s := P.sel e) (f := P.payment e) (g := fun _ => c₂)
      (fun i hi => (le_abs_self _).trans (hb e hs i hi))
    simpa [fiveAt, pairsAt, boundaryAt, hs, hi, mul_comm] using hle

theorem payment_bound (h : P.Facts) (hfans : P.Complete) {c₂ : ℝ} (hb : P.BoundaryBound c₂) :
    ∑ t, P.Y t ≥ m * (P.e₅ + (P.pairs : ℝ)/5) - c₂ * P.boundary := by
  have hi : ∑ t, (P.Y t + ∑ j, P.atTet P.payment t j) = 0 :=
    sum_eq_zero fun t _ => lemma32_identity (h.payments t)
  rw [sum_add_distrib, P.regroup] at hi
  have he := sum_le_sum (s := univ) fun e _ => P.edge_payment h hfans hb e
  simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul] at he
  simp only [e₅, pairs, boundary, Nat.cast_sum, div_eq_mul_inv]
  linarith

theorem total_score :
    factor * (∑ t, P.Y t) = ∑ t, P.Ω t - 3*dB*(∑ t, P.V t) := by
  rw [mul_sum]
  simp only [Y, score_identity, sum_sub_distrib, ← mul_sum]

theorem defect (h : P.Facts) (hfans : P.Complete) {c₂ : ℝ} (hb : P.BoundaryBound c₂)
    (n : ℕ) (v : ℝ) (ha : ∑ t, P.Ω t ≤ 4 * Real.pi * n) (hv : v ≤ ∑ t, P.V t) :
    ball * n ≥ dB * v + c₀ * (P.e₅ + (P.pairs : ℝ)/5) - factor*c₂/3*P.boundary := by
  have he := mul_le_mul_of_nonneg_left (P.payment_bound h hfans hb) factor_pos.le
  have hv' := mul_le_mul_of_nonneg_left hv dB_pos.le
  rw [c₀_eq]
  unfold ball
  linarith only [he, hv', ha, P.total_score]

def Periodic := P.Complete ∧ ∀ e, P.inside e = true

theorem full (h : P.Periodic) (e : Fin P.edges) : P.sel e = univ := h.1 e (h.2 e)

theorem regroup_full (h : P.Periodic) (w : P.Weights) :
    (∑ t, ∑ j, P.atTet w t j) = ∑ e, ∑ i, w e i := by
  rw [P.regroup]
  simp_rw [P.full h]

/-- Theorem 2(ii), for the incidence data of a periodic quotient. -/
theorem theorem2ii (h : P.Facts) (hp : P.Periodic) (n : ℕ) (v : ℝ)
    (ha : ∑ t, P.Ω t = 4 * Real.pi * n) (hv : ∑ t, P.V t = v) :
    ball * n - dB * v ≥ c₀ * (P.e₅ + (P.pairs : ℝ)/5) := by
  have hb : P.BoundaryBound 0 := fun e hn => (hn (P.full hp e)).elim
  have hd := P.defect h hp.1 hb n v ha.le hv.ge
  rw [mul_zero, zero_div, zero_mul, sub_zero] at hd
  linarith

#print axioms theorem2ii

end Patch
end P6
