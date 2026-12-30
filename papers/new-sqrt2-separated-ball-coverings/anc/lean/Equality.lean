import Patch

/-! Theorem 1, equality in the periodic case, up to the geometric
identification in [A1, Lemma 8.4]. -/
noncomputable section
open Finset Real
namespace P6

def validLabel (l : ℕ) := l = 3 ∨ l = 4 ∨ l = 6

namespace Fan

def label (f : Fan) : ℕ := min f.n 6
def price (f : Fan) (l : ℕ) (i : Fin f.n) : ℝ :=
  if l = 3 then f.G₃ i else if l = 4 then f.G₄ i else f.G₆ i

theorem labelled (f : Fan) (hn : f.n ≠ 5) :
    validLabel f.label ∧ ∑ i, f.price f.label i ≤ 0 := by
  have hd := f.deg
  rcases (show f.n = 3 ∨ f.n = 4 ∨ 6 ≤ f.n by omega) with h | h | h
  · have hl : f.label = 3 := by simp [label,h]
    refine ⟨.inl hl, ?_⟩
    simpa [price, hl] using (f.price3 h).le
  · have hl : f.label = 4 := by simp [label,h]
    refine ⟨.inr (.inl hl), ?_⟩
    simpa [price, hl] using f.price4 h
  · have hl : f.label = 6 := min_eq_right h
    refine ⟨.inr (.inr hl), ?_⟩
    simpa [price, hl] using f.price6 h

theorem degree_of_angles (f : Fan) (l : ℕ) (hl : 0 < l)
    (h : ∀ i, f.t i = 2*π/l) : f.n = l := by
  have ht := f.total
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hn : (l : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, div_eq_iff hn, mul_comm (2*π)] at ht
  exact_mod_cast (mul_right_cancel₀ (by positivity : (2 : ℝ)*π ≠ 0) ht)

end Fan

namespace Patch

variable (P : Patch)

/-- A general assignment on the six local edges, before choosing the
minimum of the actual degree and 6. -/
def S (t : Fin P.tets) (l : Fin 6 → ℕ) :=
  P.Y t + ∑ j, P.atTet (fun e => (P.fan e).price (l j)) t j

def labels (t : Fin P.tets) (j : Fin 6) := (P.fan (P.edge t j)).label
def angle : P.Weights := fun e => (P.fan e).t

/-- The local edges are ordered 01,02,03,12,13,23. Opposite pairs
have indices summing to five. -/
def OppositePair (long : Fin 6 → Prop) :=
  ∃ j l : Fin 6, j.val + l.val = 5 ∧ ∀ i, long i ↔ i = j ∨ i = l

/-- Proposition 2.3(i) and the dihedral angles of D₀. The predicates
D₀ and long refer to representatives and their local edges. -/
structure Reference (D₀ : Fin P.tets → Prop) (long : Fin P.tets → Fin 6 → Prop) : Prop where
  nonneg : ∀ t l, (∀ j, validLabel (l j)) → 0 ≤ P.S t l
  equality : ∀ t l, (∀ j, validLabel (l j)) → P.S t l = 0 →
    D₀ t ∧ ∀ j, (long t j ∧ l j = 4) ∨ (¬long t j ∧ l j = 6)
  pattern : ∀ t, D₀ t → OppositePair (long t)
  angles : ∀ t, D₀ t → ∀ j,
    (long t j → P.atTet P.angle t j = π/2) ∧ (¬long t j → P.atTet P.angle t j = π/3)

def BccType (D₀ : Fin P.tets → Prop) (long : Fin P.tets → Fin 6 → Prop) : Prop :=
  ∀ t, D₀ t ∧ OppositePair (long t) ∧ ∀ j, (long t j ∧ (P.fan (P.edge t j)).n = 4) ∨
    (¬long t j ∧ (P.fan (P.edge t j)).n = 6)

theorem no_fives (h : P.Facts) (hp : P.Periodic) (n : ℕ) (v : ℝ)
    (ha : ∑ t, P.Ω t = 4*π*n) (hv : ∑ t, P.V t = v) (hd : ball*n = dB*v) :
    ∀ e, (P.fan e).n ≠ 5 := by
  have h₂ := P.theorem2ii h hp n v ha hv
  have hzero : P.e₅ = 0 := by
    by_contra hn
    have hpos : (0 : ℝ) < P.e₅ := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h' : 0 < c₀ * (P.e₅ + (P.pairs : ℝ)/5) := by have := c₀_pos; positivity
    linarith
  intro e he
  have hle : P.fiveAt e ≤ P.e₅ := single_le_sum (f := P.fiveAt) (fun _ _ => Nat.zero_le _) (mem_univ e)
  rw [hzero] at hle
  simp [fiveAt, hp.2 e, he] at hle

theorem vanishing {D₀ : Fin P.tets → Prop} {long : Fin P.tets → Fin 6 → Prop}
    (href : P.Reference D₀ long) (hp : P.Periodic)
    (hn : ∀ e, (P.fan e).n ≠ 5) (hy : ∑ t, P.Y t = 0) :
    ∀ t, P.S t (P.labels t) = 0 := by
  have hvalid : ∀ t j, validLabel (P.labels t j) :=
    fun t j => ((P.fan _).labelled (hn (P.edge t j))).1
  have hnon : ∀ t ∈ univ, 0 ≤ P.S t (P.labels t) :=
    fun t _ => href.nonneg t _ (hvalid t)
  let w : P.Weights := fun e => (P.fan e).price (P.fan e).label
  have ht : ∑ t, P.S t (P.labels t) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hnon)
    change (∑ t, (P.Y t + ∑ j, P.atTet w t j)) ≤ 0
    rw [sum_add_distrib, P.regroup_full hp, hy, zero_add]
    exact sum_nonpos fun e _ => ((P.fan e).labelled (hn e)).2
  exact fun t => (sum_eq_zero_iff_of_nonneg hnon).mp ht t (mem_univ _)

theorem transfer {R : (e : Fin P.edges) → Fin (P.fan e).n → Prop} (hp : P.Periodic)
    (h : ∀ t j, R (P.edge t j) (P.incidence (t,j)).2.val) : ∀ e i, R e i := by
  intro e i
  have hi : i ∈ P.sel e := by rw [P.full hp]; exact mem_univ _
  obtain ⟨⟨t,j⟩,ht⟩ := P.incidence.surjective ⟨e,i,hi⟩
  have hj := h t j
  unfold edge at hj
  rw [ht] at hj
  exact hj

theorem rigid {D₀ : Fin P.tets → Prop} {long : Fin P.tets → Fin 6 → Prop}
    (href : P.Reference D₀ long) (hp : P.Periodic)
    (hn : ∀ e, (P.fan e).n ≠ 5) (hz : ∀ t, P.S t (P.labels t) = 0) :
    P.BccType D₀ long := by
  have eq := fun t => href.equality t (P.labels t)
    (fun j => ((P.fan _).labelled (hn (P.edge t j))).1) (hz t)
  have gaps : ∀ e i, (P.fan e).t i = 2*π/(P.fan e).label := by
    apply P.transfer (R := fun e i => (P.fan e).t i = 2*π/(P.fan e).label) hp
    intro t j
    change P.atTet P.angle t j = 2*π/P.labels t j
    have a := href.angles t (eq t).1 j
    rcases (eq t).2 j with ⟨hl,hk⟩ | ⟨hs,hk⟩
    · rw [a.1 hl, hk]; push_cast; ring
    · rw [a.2 hs, hk]; push_cast; ring
  have deg : ∀ e, (P.fan e).n = (P.fan e).label := by
    intro e
    have := (P.fan e).deg
    exact (P.fan e).degree_of_angles _ (by unfold Fan.label; omega) (gaps e)
  intro t
  refine ⟨(eq t).1, href.pattern t (eq t).1, fun j => ?_⟩
  rw [deg]
  exact (eq t).2 j

/-- Theorem 1, periodic equality step through bcc type. -/
theorem periodic_equality {D₀ : Fin P.tets → Prop} {long : Fin P.tets → Fin 6 → Prop}
    (h : P.Facts) (hp : P.Periodic) (href : P.Reference D₀ long) (n : ℕ) (v : ℝ)
    (ha : ∑ t, P.Ω t = 4*π*n) (hv : ∑ t, P.V t = v)
    (hvpos : 0 < v) (hd : (n : ℝ)/v = rhoB) : P.BccType D₀ long := by
  have he := (div_eq_iff hvpos.ne').mp hd
  have hb : ball*n = dB*v := by rw [he, ← mul_assoc, density_constant]
  have hn := P.no_fives h hp n v ha hv hb
  have hy : ∑ t, P.Y t = 0 := by
    have hs := P.total_score
    rw [ha, hv] at hs
    unfold ball at hb
    exact (mul_eq_zero.mp (show factor * (∑ t, P.Y t) = 0 by linarith)).resolve_left factor_pos.ne'
  exact P.rigid href hp hn (P.vanishing href hp hn hy)

#print axioms periodic_equality

end Patch
end P6
