import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- First four complete sections of CGandGameEngineLearner/goldbach-proofs
   BatchWalkBarrier.lean 14b0f710e77dc398e55ef3aeed80fc3851b47cf3
   Apache-2.0, see APACHE-2.0.txt.
   Only the imports are reduced here to limit memory use. -/

section FileWalkBarrier

namespace AdjacentPair.Walk
noncomputable section

/-- A symmetric substochastic transition, with a normalized averaging functional. -/
structure Kernel (α : Type*) where
  E : (α → ℝ) →ₗ[ℝ] ℝ
  T : Module.End ℝ (α → ℝ)
  positive : ∀ f, 0 ≤ f → 0 ≤ E f
  normalized : E 1 = 1
  preserve : ∀ f, 0 ≤ f → 0 ≤ T f
  subunit : T 1 ≤ 1
  symm : ∀ f g, E (f * T g) = E (T f * g)

namespace Kernel
variable {α : Type*} (A : Kernel α) {f g : α → ℝ}

theorem mono (h : f ≤ g) : A.E f ≤ A.E g := by
  have hh := A.positive (g - f) (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at hh

theorem tmono (h : f ≤ g) : A.T f ≤ A.T g := by
  have hh := A.preserve (g - f) (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at hh

@[simp] theorem econst (r : ℝ) : A.E (fun _ => r) = r := by
  rw [show (fun _ : α => r) = r • (1 : α → ℝ) by ext; simp, map_smul,
    A.normalized, smul_eq_mul, mul_one]

theorem upper (r : ℝ) (h : ∀ x, f x ≤ r) : A.E f ≤ r :=
  (A.mono (g := fun _ => r) h).trans_eq (A.econst r)

theorem E_sq_nonneg (f : α → ℝ) : 0 ≤ A.E (f ^ 2) :=
  A.positive _ (fun x => sq_nonneg (f x))

theorem mul_le (h : ∀ x, |f x| ≤ g x) : |A.E f| ≤ A.E g := by
  refine abs_le.mpr ⟨?_, A.mono fun x => (abs_le.mp (h x)).2⟩
  rw [← map_neg]
  exact A.mono fun x => (abs_le.mp (h x)).1

end Kernel

def box {α : Type*} (f : α → ℝ) : Prop := 0 ≤ f ∧ f ≤ 1

namespace box
variable {α : Type*} {f g : α → ℝ}

theorem one : box (1 : α → ℝ) := ⟨zero_le_one, le_rfl⟩

theorem compl (h : box f) : box (1 - f) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem mul (h : box f) (k : box g) : box (f * g) :=
  ⟨fun x => mul_nonneg (h.1 x) (k.1 x),
   fun x => (mul_le_of_le_one_right (h.1 x) (k.2 x)).trans (h.2 x)⟩

theorem pow (h : box f) (m : ℕ) : box (f ^ m) :=
  ⟨fun x => pow_nonneg (h.1 x) m, fun x => pow_le_one₀ (h.1 x) (h.2 x)⟩

theorem step (h : box f) (A : Kernel α) : box (A.T f) :=
  ⟨A.preserve _ h.1, (A.tmono h.2).trans A.subunit⟩
end box

theorem geom_decay {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1) (n : ℕ) :
    (1 - t) * t ^ n ≤ 1 / ((n:ℝ) + 1) := by
  have aux : ((n : ℝ) + 1) * t ^ n ≤ ∑ i ∈ Finset.range (n+1), t^i := by
    calc
      _ = ∑ _i ∈ Finset.range (n+1), t^n := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one h u (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hmul := mul_le_mul_of_nonneg_right aux (sub_nonneg.mpr u)
  rw [geom_sum_mul_neg] at hmul
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n + 1)]
  linarith only [hmul, pow_nonneg h (n+1)]

theorem geom_defect {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1) (n : ℕ) :
    1 - (1 - t) ^ n ≤ (n:ℝ) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := mul_le_of_le_one_left h (pow_le_one₀ (sub_nonneg.mpr u) (sub_le_self (1:ℝ) h) (n := n))
    rw [pow_succ, Nat.cast_succ]
    linarith only [h', ih]

namespace Kernel
variable {α : Type*} (A : Kernel α)

/-- The row vanishes away from the range of the clipped output and equals one on primes. -/
def leftTest (P : α → ℝ) (C : ℝ) (x : α) : ℝ := 1 - min C (A.T P x) / C

def test (P : α → ℝ) (C : ℝ) (n k : ℕ) : α → ℝ :=
  let g := (A.leftTest P C) ^ n
  g * (1 - A.T g) ^ k

variable {P V : α → ℝ} {C : ℝ}

theorem leftTest_box (hp : 0 ≤ P) (hc : 0 < C) : box (A.leftTest P C) := by
  have ht := A.preserve P hp
  constructor
  · intro x
    exact sub_nonneg.mpr ((div_le_one hc).mpr (min_le_left C (A.T P x)))
  · intro x
    exact sub_le_self 1 (div_nonneg (le_min hc.le (ht x)) hc.le)

theorem test_box (hp : 0 ≤ P) (hc : 0 < C) (n k : ℕ) : box (A.test P C n k) := by
  have h := (A.leftTest_box hp hc).pow n
  exact h.mul (((h.step A).compl).pow k)

theorem prime_test_lower (hp : 0 ≤ P) (hc : 0 < C)
    (hmiss : ∀ x, P x ≠ 0 → A.T P x = 0) (n k : ℕ) (hn : 0 < n) :
    A.E P - A.E (P * A.test P C n k) ≤ (k:ℝ) * (C / ((n:ℝ) + 1)) := by
  let g := (A.leftTest P C) ^ n
  have hg : box g := (A.leftTest_box hp hc).pow n
  have hw := hg.step A
  have hw' : A.E (P * A.T g) ≤ C / ((n:ℝ) + 1) := by
    rw [A.symm]
    apply A.upper
    intro x
    change A.T P x * (1 - min C (A.T P x) / C) ^ n ≤ _
    rcases le_total C (A.T P x) with h|h
    · rw [min_eq_left h, div_self hc.ne', sub_self, zero_pow hn.ne', mul_zero]
      positivity
    · rw [min_eq_right h]
      have hx : 0 ≤ A.T P x := A.preserve _ hp x
      have H := geom_decay (sub_nonneg.mpr ((div_le_one hc).mpr h))
        (sub_le_self 1 (div_nonneg hx hc.le)) n
      calc
        _ = C * ((1 - (1 - A.T P x / C)) * (1 - A.T P x / C)^n) := by
          field_simp
          ring
        _ ≤ C * (1 / ((n:ℝ) + 1)) := mul_le_mul_of_nonneg_left H hc.le
        _ = _ := by ring
  calc
    _ = A.E (P - P * A.test P C n k) := (map_sub _ _ _).symm
    _ ≤ A.E ((k:ℝ) • (P * A.T g)) := by
      apply A.mono
      intro x
      change P x - P x * (g x * (1 - A.T g x) ^ k) ≤ (k:ℝ) * (P x * A.T g x)
      by_cases hx : P x = 0
      · simp [hx]
      have he : g x = 1 := by simp [g, leftTest, hmiss x hx, min_eq_right hc.le]
      rw [he]
      have h := mul_le_mul_of_nonneg_left (geom_defect (hw.1 x) (hw.2 x) k) (hp x)
      change P x * (1 - (1 - A.T g x) ^ k) ≤ P x * (k * A.T g x) at h
      linarith only [h]
    _ ≤ _ := by
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hw' (by positivity)

theorem test_density (hp : 0 ≤ P) (hc : 0 < C) (n k : ℕ) :
    2 * A.E (A.test P C n k) ≤ 2 - A.E (A.T 1) + 1 / ((k:ℝ) + 1) := by
  let f := A.test P C n k
  let g := (A.leftTest P C) ^ n
  have hf : box f := A.test_box hp hc n k
  have hg : box g := (A.leftTest_box hp hc).pow n
  have hw := hg.step A
  have hfg : f ≤ g :=
    fun x => mul_le_of_le_one_right (hg.1 x) ((hw.compl.pow k).2 x)
  have small : A.E (f * A.T f) ≤ 1 / ((k:ℝ) + 1) := by
    apply A.upper
    intro x
    calc
      _ ≤ f x * A.T g x := mul_le_mul_of_nonneg_left (A.tmono hfg x) (hf.1 x)
      _ = g x * ((1 - (1 - A.T g x)) * (1 - A.T g x) ^ k) := by
        change g x * (1 - A.T g x)^k * A.T g x = _
        ring
      _ ≤ 1 / ((k:ℝ) + 1) := by
        apply le_trans _ (geom_decay (show 0 ≤ 1 - A.T g x from hw.compl.1 x)
          (hw.compl.2 x) k)
        exact mul_le_of_le_one_left (by
          rw [sub_sub_cancel]
          exact mul_nonneg (hw.1 x) (pow_nonneg (hw.compl.1 x) k)) (hg.2 x)
  have lower : 0 ≤ A.E ((1-f) * A.T (1-f)) :=
    A.positive _ (fun x => mul_nonneg (hf.compl.1 x) (A.preserve _ hf.compl.1 x))
  have lower' : A.E f - (1 - A.E (A.T 1)) ≤ A.E (f * A.T 1) := by
    have h := A.mono (show f * (1 - A.T 1) ≤ 1 - A.T 1 from
      fun x => mul_le_of_le_one_left (sub_nonneg.mpr (A.subunit x)) (hf.2 x))
    rw [mul_sub, mul_one, map_sub, map_sub, A.normalized] at h
    linarith
  have adj := A.symm f 1
  rw [mul_one] at adj
  rw [map_sub, sub_mul, one_mul, mul_sub, map_sub, map_sub, map_sub] at lower
  change 2 * A.E f ≤ _
  linarith only [lower', lower, adj, small]

/-- A quantitative obstruction, requiring only one polynomial test of the ordinary column. -/
theorem barrier (hp : 0 ≤ P) (hc : 0 < C)
    (hmiss : ∀ x, P x ≠ 0 → A.T P x = 0) (n k : ℕ) (hn : 0 < n)
    {γ η ε : ℝ} (hγ : 0 ≤ γ)
    (he : 1 - ε ≤ A.E (A.T 1))
    (hP : 1 - ε ≤ A.E P)
    (hV : γ - ε ≤ A.E V)
    (ht : A.E (V * A.test P C n k) ≤ γ * A.E (A.test P C n k) + ε)
    (hd : A.E (fun x => |V x - P x|) ≤ 1 - η) :
    η ≤ (4 + γ) * ε + γ / ((k:ℝ) + 1) + 2 * k * (C / ((n:ℝ) + 1)) := by
  let f := A.test P C n k
  have hbox := A.test_box hp hc n k
  have cmp : A.E (P * f) - A.E (V * f) ≤ A.E (fun x => |V x - P x|) / 2 +
      (A.E P - A.E V) / 2 := by
    have h := A.mono (show (2 : ℕ) • (P * f - V * f) - (P - V) ≤
        (fun x => |V x - P x|) from by
      intro x
      change (2:ℕ) • (P x * f x - V x * f x) - (P x - V x) ≤ |V x - P x|
      have h1 : 0 ≤ f x := hbox.1 x
      have h2 : f x ≤ 1 := hbox.2 x
      rw [two_smul]
      rcases le_total (V x) (P x) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) h1])
    rw [two_smul, map_sub, map_add, map_sub, map_sub] at h
    linarith
  have hh := A.prime_test_lower hp hc hmiss n k hn
  have ht' := mul_le_mul_of_nonneg_left (A.test_density hp hc n k) hγ
  unfold f at cmp
  rw [div_eq_mul_one_div γ]
  linarith only [he, hP, hV, ht, hd, hh, ht', cmp,
    mul_le_mul_of_nonneg_left he hγ]

end Kernel
end
end AdjacentPair.Walk

end FileWalkBarrier

section FileWalkEnergy

namespace AdjacentPair.Walk
noncomputable section
variable {α : Type*}

def Sym (E : (α → ℝ) →ₗ[ℝ] ℝ) (T : Module.End ℝ (α → ℝ)) : Prop :=
  ∀ f g, E (f * T g) = E (T f * g)

theorem cauchy (E : (α → ℝ) →ₗ[ℝ] ℝ) (hE : ∀ f, 0 ≤ f → 0 ≤ E f)
    (f g : α → ℝ) : E (f * g) ^ 2 ≤ E (f ^ 2) * E (g ^ 2) := by
  have h (t : ℝ) : 0 ≤ E (f ^ 2) * (t * t) + 2 * E (f * g) * t + E (g ^ 2) := by
    have hh := hE ((t • f + g) ^ 2) (fun x => sq_nonneg _)
    rw [show (t • f + g) ^ 2 = (t ^ 2) • (f ^ 2) + (2 * t) • (f * g) + g ^ 2 by
      ext x; simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring,
      map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
    linarith only [hh]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

namespace Sym
variable {E : (α → ℝ) →ₗ[ℝ] ℝ} {T : Module.End ℝ (α → ℝ)}

theorem pow (h : Sym E T) (n : ℕ) : Sym E (T^n) := by
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    calc
      _ = E (f * T ((T^n) g)) := by rw [pow_succ']; rfl
      _ = E (T f * (T^n) g) := h _ _
      _ = E ((T^n) (T f) * g) := ih _ _
      _ = _ := by rw [pow_succ]; rfl

theorem subSq (h : Sym E T) : Sym E (1 - T * T) := by
  intro f g
  change E (f * (g - T (T g))) = E ((f - T (T f)) * g)
  rw [mul_sub, sub_mul, map_sub, map_sub, h f, h (T f)]

theorem double (h : Sym E T) (n : ℕ) (f : α → ℝ) :
    E (f * (T^(n+n)) f) = E ((T^n) f ^ 2) := by
  rw [pow_add, mul_apply_eq_comp, h.pow n f, sq]

/-- Iterate Cauchy at powers of two without diagonalizing the operator. -/
theorem dyadic (h : Sym E T) (hE : ∀ f, 0 ≤ f → 0 ≤ E f)
    (f : α → ℝ) (hf : E (f ^ 2) ≤ 1) (k : ℕ) :
    E (f * T f) ^ (2^k) ≤ E (f * (T^(2^k)) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, pow_add, h.double]
    have c := cauchy E hE f ((T^(2^k)) f)
    have hmul := mul_le_of_le_one_left
      (show 0 ≤ E ((T^(2^k)) f ^ 2) from hE _ (fun _ => sq_nonneg _)) hf
    cases k with
    | zero => simpa [sq] using c.trans hmul
    | succ j =>
      rw [← sq]
      apply le_trans _ (c.trans hmul)
      exact pow_le_pow_left₀ (Even.pow_nonneg ((even_two).pow_of_ne_zero (Nat.succ_ne_zero j)) _) ih 2

theorem power_energy (h : Sym E T) (hE : ∀ f, 0 ≤ f → 0 ≤ E f)
    (f : α → ℝ) (hf : E (f ^ 2) ≤ 1) (k : ℕ) :
    E (T f ^ 2) ^ (2^k) ≤ E ((T^(2^k)) f ^ 2) := by
  have m := (h.pow 2).dyadic hE f hf k
  rw [← pow_mul, Nat.two_mul, h.double, show 2 = 1 + 1 by rfl, h.double, pow_one] at m
  exact m

end Sym

def Small {α : Type*} (f : α → ℝ) (B : ℝ) : Prop := ∀ x, |f x| ≤ B

namespace Kernel
variable (A : Kernel α) {f g : α → ℝ} {B : ℝ}

theorem selfAdj : Sym A.E A.T := A.symm

theorem small_step (h : Small f B) : Small (A.T f) B := by
  intro x
  have hb : 0 ≤ B := (abs_nonneg _).trans (h x)
  have ht : A.T (B • (1 : α → ℝ)) x ≤ B := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right hb (A.subunit x)
  have hu := A.tmono (show f ≤ B • (1 : α → ℝ) by
    intro y; simpa using (abs_le.mp (h y)).2) x
  have hl := A.tmono (show -f ≤ B • (1 : α → ℝ) by
    intro y; simpa using neg_le.mp (abs_le.mp (h y)).1) x
  rw [map_neg, Pi.neg_apply] at hl
  exact abs_le.mpr ⟨neg_le.mp (hl.trans ht),hu.trans ht⟩

theorem small_pow (h : Small f B) (m : ℕ) : Small ((A.T^m) f) B := by
  induction m with
  | zero => simpa
  | succ m ih => rw [pow_succ']; exact A.small_step ih

theorem jensen (f : α → ℝ) : A.T f ^ 2 ≤ A.T (f ^ 2) := by
  intro x
  let c := A.T f x
  have h := A.preserve ((f - c • (1 : α → ℝ)) ^ 2) (fun _ => sq_nonneg _) x
  rw [show (f - c • (1 : α → ℝ)) ^ 2 =
      f^2 - (2*c) • f + (c^2) • (1 : α → ℝ) by
      ext; simp only [Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, Pi.one_apply,
        Pi.add_apply, smul_eq_mul]; ring, map_add, map_sub, map_smul, map_smul] at h
  change 0 ≤ A.T (f ^ 2) x - 2 * c * c + c ^ 2 * A.T 1 x at h
  have hh := mul_le_of_le_one_right (sq_nonneg c) (A.subunit x)
  change c ^ 2 ≤ _
  linarith

theorem contraction (f : α → ℝ) : A.E (A.T f ^ 2) ≤ A.E (f ^ 2) := by
  apply le_trans (A.mono (A.jensen f))
  rw [← one_mul (A.T (f ^ 2)), A.symm]
  exact A.mono (fun x => mul_le_of_le_one_left (sq_nonneg _) (A.subunit x))

theorem contraction_pow (m : ℕ) (f : α → ℝ) :
    A.E ((A.T^m) f ^ 2) ≤ A.E (f ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' A.T, mul_apply_eq_comp]
    exact (A.contraction _).trans ih

/-- The part still to be approximated after one descent step. -/
def error (m : ℕ) : Module.End ℝ (α → ℝ) := 1 - A.T^m * A.T^m

theorem error_apply (m : ℕ) (f : α → ℝ) :
    A.error m f = f - (A.T ^ m) ((A.T ^ m) f) := rfl

theorem error_comm (m : ℕ) (f : α → ℝ) :
    A.error m ((A.T^m) f) = (A.T^m) (A.error m f) := by
  rw [error_apply, error_apply, map_sub]

theorem error_descent (m : ℕ) (f : α → ℝ) :
    A.E (A.error m f ^ 2) + A.E ((A.T^m) f ^ 2) ≤ A.E (f ^ 2) := by
  rw [error_apply, sub_sq, two_mul, add_mul,
    map_add, map_sub, map_add, (A.selfAdj.pow m) f]
  have hh := A.contraction_pow m ((A.T^m) f)
  rw [← sq]
  linarith

theorem error_contraction (m : ℕ) (f : α → ℝ) :
    A.E (A.error m f ^ 2) ≤ A.E (f ^ 2) :=
  (le_add_of_nonneg_right (A.E_sq_nonneg _)).trans (A.error_descent m f)

theorem error_pow (m n : ℕ) (f : α → ℝ) :
    A.E (((A.error m)^n) f ^ 2) ≤ A.E (f ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (A.error m), mul_apply_eq_comp]
    exact (A.error_contraction _ _).trans ih

theorem error_pair (m n : ℕ) (f : α → ℝ) :
    A.E (((A.error m)^(n+n)) f ^ 2) ≤ A.E (f * ((A.error m)^(n+n)) f) := by
  have he : Sym A.E (A.error m) := (A.selfAdj.pow m).subSq
  rw [he.double,
    pow_add, mul_apply_eq_comp]
  exact A.error_pow _ _ _

theorem error_energy (m n : ℕ) (f : α → ℝ) :
    A.E (((A.error m)^n) f ^ 2) + (n:ℝ) *
      A.E ((A.T^m) (((A.error m)^n) f) ^ 2) ≤ A.E (f ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (A.error m), mul_apply_eq_comp, Nat.cast_succ]
    let g := (A.error m ^ n) f
    have hd := A.error_descent m g
    have hc := A.error_contraction m ((A.T^m) g)
    rw [A.error_comm] at hc
    change A.E (g ^ 2) + (n:ℝ) * A.E ((A.T^m) g ^ 2) ≤ A.E (f^2) at ih
    change A.E ((A.error m g)^2) + (n + 1 : ℝ) *
      A.E ((A.T^m) (A.error m g) ^ 2) ≤ _
    linarith only [ih, hd, hc, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)]

theorem error_small (hf : Small f B) (m n : ℕ) :
    Small (((A.error m)^n) f) (2^n * B) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ' (A.error m), mul_apply_eq_comp, error_apply, pow_succ]
    intro x
    apply le_trans (abs_sub _ _)
    have h := (A.small_pow (A.small_pow ih m) m) x
    exact (add_le_add (ih x) h).trans_eq (by ring)

/-- An approximant can always be taken to be one single long even power. -/
theorem error_representation (hf : Small f B) (hB : 0 ≤ B) (m n : ℕ) :
    ∃ g : α → ℝ, Small g (2^n * B) ∧
      ((A.error m)^n) f = f - (A.T^(m+m)) g := by
  induction n with
  | zero =>
    refine ⟨0, fun x => ?_, by simp⟩
    simp [hB]
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨g + ((A.error m)^n) f, ?_, ?_⟩
    · intro x
      rw [pow_succ]
      apply le_trans (abs_add_le _ _)
      exact (add_le_add (hg x) (A.error_small hf m n x)).trans_eq (by ring)
    · rw [pow_succ' (A.error m), mul_apply_eq_comp, error_apply, pow_add, mul_apply_eq_comp,
        map_add, map_add, he]
      rw [pow_add, mul_apply_eq_comp]
      abel

end Kernel
end
end AdjacentPair.Walk

end FileWalkEnergy

section FileWalkApprox

namespace AdjacentPair.Walk
noncomputable section
variable {α : Type*}

def Dom (ν f : α → ℝ) (B : ℝ) : Prop := ∀ x, |f x| ≤ B * ν x

namespace Kernel
variable (A : Kernel α) {f g ν : α → ℝ} {B t : ℝ}

def weight (ν : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ :=
  A.E.comp (LinearMap.mul ℝ (α → ℝ) ν)

theorem weight_apply (ν f : α → ℝ) : A.weight ν f = A.E (ν * f) := rfl

theorem weight_pos (hν : 0 ≤ ν) : ∀ f, 0 ≤ f → 0 ≤ A.weight ν f :=
  fun _f hf => A.positive _ (fun x => mul_nonneg (hν x) (hf x))

theorem weight_bound (hν : 0 ≤ ν) {K : ℝ} (h : Dom ν f K) :
    A.E (f * g) ^ 2 ≤ K ^ 2 * A.E ν * A.E (ν * g ^ 2) := by
  have : |A.E (f * g)| ≤ |K| * A.weight ν (fun x => |g x|) := by
    have hh := A.mul_le (f := f*g) (g := |K| • (ν * (fun x => |g x|))) (fun x => by
      change |f x * g x| ≤ |K| * (ν x * |g x|)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((h x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hν x))) (abs_nonneg _))
    rw [map_smul, smul_eq_mul] at hh
    exact hh
  have c := cauchy (A.weight ν) (A.weight_pos hν) 1 (fun x => |g x|)
  rw [one_mul, one_pow, show (fun x => |g x|) ^ 2 = g ^ 2 by ext; simp,
      weight_apply A ν 1, mul_one] at c
  have hh := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sq_abs, mul_pow, sq_abs] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left c (sq_nonneg _))

theorem small_E (hf : Small f 1) : A.E (f^2) ≤ 1 := by
  apply A.upper
  intro x
  rw [Pi.pow_apply, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hf x)

theorem below_weight (hν : ∀ x, 1 ≤ 2 * ν x) (f : α → ℝ) :
    A.E (f ^ 2) ≤ 2 * A.E (ν * f ^ 2) := by
  rw [two_mul, ← map_add, ← add_mul]
  apply A.mono
  intro x
  apply le_mul_of_one_le_left (sq_nonneg (f x))
  change 1 ≤ ν x + ν x
  simpa [two_mul] using hν x

/-- One-sided quadratic transfer is enough. -/
def Quadratic (ν : α → ℝ) (B ε : ℝ) : Prop :=
  ∀ f, Dom ν f B → A.E (ν * A.T f ^ 2) ≤ A.E (A.T f ^ 2) + ε

def Row (ν : α → ℝ) (B ε : ℝ) (f : α → ℝ) : Prop :=
  Small f 1 ∧ ∃ p, Dom ν p B ∧ A.E (ν * (f - A.T p) ^ 2) ≤ ε

theorem estimate_error (hν : 0 ≤ ν) (hν' : ∀ x, 1 ≤ 2 * ν x) (hν'' : A.E ν ≤ 2)
    (hB : 0 ≤ B) (ht : 0 < t) (j n : ℕ)
    (hn : 1 ≤ ((n+n:ℕ) : ℝ) * ((t^2)^(2^j)))
    (hyp : A.Quadratic ν (2 * 2^(n+n)) (t^2))
    (hr : A.Row ν B (t^2) f) :
    A.E (((A.error (2^j))^(n+n)) f ^ 2) ≤ (2 + 3 * B) * t := by
  obtain ⟨hf,p,hp,he⟩ := hr
  let m := 2^j
  let r := ((A.error m)^(n+n)) f
  have hr0 : 0 ≤ A.E (r ^ 2) := A.E_sq_nonneg _
  have hr1 : A.E (r ^ 2) ≤ 1 := (A.error_pow m _ _).trans (A.small_E hf)
  have low : A.E (A.T r ^ 2) ≤ t ^ 2 := by
    have hh := (A.error_energy m (n+n) f).trans (A.small_E hf)
    have hu : 0 < ((n+n:ℕ):ℝ) := by
      by_contra! hu
      have hu' := mul_nonpos_of_nonpos_of_nonneg hu (show 0 ≤ (t^2)^(2^j) by positivity)
      linarith only [hu',hn]
    have hx : A.E ((A.T^m) r ^ 2) ≤ (t^2)^(2^j) := by
      apply le_of_mul_le_mul_left _ hu
      change A.E (r ^ 2) + ((n+n:ℕ):ℝ) * A.E ((A.T^m) r ^ 2) ≤ 1 at hh
      linarith only [hr0,hh,hn]
    exact le_of_pow_le_pow_left₀ (by positivity : 2^j ≠ (0:ℕ))
      (by positivity) ((A.selfAdj.power_energy A.positive r hr1 j).trans hx)
  have hv : A.E (ν * A.T r ^ 2) ≤ 2 * t ^ 2 := by
    have hsmall : Dom ν r (2 * 2^(n+n)) := by
      intro x
      apply le_trans (A.error_small hf m (n+n) x)
      have h := mul_le_mul_of_nonneg_left (hν' x) (show (0:ℝ) ≤ 2^(n+n) by positivity)
      linarith only [h]
    exact (hyp r hsmall).trans (by linarith)
  have hfirst : A.E ((f - A.T p) * r) ≤ 2 * t := by
    have hc := cauchy _ A.positive (f - A.T p) r
    have hh := hc.trans (mul_le_of_le_one_right (A.E_sq_nonneg _) hr1)
    have hhh := A.below_weight hν' (f - A.T p)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
      (by linarith only [hh,hhh,he,sq_nonneg t])
  have hsecond : A.E (p * A.T r) ≤ 2 * B * t := by
    have hw := A.weight_bound (g := A.T r) hν hp
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
    calc
      _ ≤ B^2 * A.E ν * A.E (ν * A.T r ^ 2) := hw
      _ ≤ B^2 * 2 * (2 * t^2) := by
        have hm : 0 ≤ A.E ν := A.positive ν hν
        have ht' : 0 ≤ A.E (ν * A.T r ^ 2) := A.weight_pos hν _ (fun x => sq_nonneg _)
        gcongr
      _ = _ := by ring
  rw [sub_mul, map_sub, ← A.symm p r] at hfirst
  have hc : A.E (r ^ 2) ≤ A.E (f * r) := A.error_pair m n f
  change A.E (r ^ 2) ≤ _
  linarith only [hfirst,hsecond,hc,mul_nonneg hB ht.le]


theorem approx_error (hν : 0 ≤ ν) (hν' : ∀ x, 1 ≤ 2 * ν x) (hν'' : A.E ν ≤ 2)
    (hB : 0 ≤ B) (ht : 0 < t) (ht' : t ≤ 1) (j n : ℕ)
    (hn : 1 ≤ ((n+n:ℕ) : ℝ) * ((t^2)^(2^j)))
    (hyp : A.Quadratic ν (B + 2 * 2^(n+n)) (t^2))
    (hr : A.Row ν B (t^2) f) :
    ∃ g : α → ℝ, Small g (2^(n+n)) ∧
      A.E (ν * (f - (A.T^(2^j+2^j)) g)^2) ≤ (20 + 12 * B) * t := by
  let m : ℕ := 2^j
  have he := A.estimate_error hν hν' hν'' hB ht j n hn (by
    intro r h
    exact hyp _ (fun x => (h x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hB) (hν x)))) hr
  obtain ⟨hf,p,hp,hp'⟩ := hr
  obtain ⟨g,hg,heq⟩ := A.error_representation hf zero_le_one m (n+n)
  rw [mul_one] at hg
  refine ⟨g,hg,?_⟩
  let r := f - (A.T^(m+m)) g
  let u := (A.T^(m+m-1)) g
  let v := p - u
  have hm : 0 < m := by unfold m; positivity
  have htu : A.T u = (A.T^(m+m)) g := by
    unfold u
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have htv : A.T v = r - (f - A.T p) := by
    unfold v r
    rw [map_sub, htu]
    abel
  have hv : Dom ν v (B + 2 * 2^(n+n)) := by
    intro x
    apply le_trans (abs_sub (p x) (u x))
    rw [add_mul]
    refine add_le_add (hp x) ?_
    have hu : |u x| ≤ 2 ^ (n+n) := A.small_pow hg _ x
    have hx := mul_le_mul_of_nonneg_left (hν' x) (show (0:ℝ) ≤ 2^(n+n) by positivity)
    linarith only [hu,hx]
  have hr : A.E (r ^ 2) ≤ (2+3*B)*t := by
    unfold r
    rw [← heq]
    exact he
  have h₁ : A.E (A.T v ^ 2) ≤ 2 * A.E (r ^ 2) + 2 * A.E ((f - A.T p) ^ 2) := by
    rw [htv, two_mul, two_mul, ← map_add, ← map_add, ← map_add]
    apply A.mono
    intro x
    simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
    nlinarith only [sq_nonneg (r x + (f x - A.T p x))]
  have h₂ : A.E ((f - A.T p) ^ 2) ≤ 2 * t^2 :=
    (A.below_weight hν' _).trans (by linarith only [hp'])
  have h₃ : A.E (ν * r ^ 2) ≤
      2 * A.E (ν * A.T v ^ 2) + 2 * A.E (ν * (f - A.T p) ^ 2) := by
    rw [htv]
    have hm' := A.mono (show ν * r ^ 2 ≤
        ν * (r - (f - A.T p))^2 + ν * (r - (f - A.T p))^2 +
        (ν * (f - A.T p)^2 + ν * (f - A.T p)^2) from by
      rw [← mul_add, ← mul_add, ← mul_add]
      intro x
      simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
      apply mul_le_mul_of_nonneg_left _ (hν x)
      nlinarith only [sq_nonneg (r x - 2 * (f x - A.T p x))])
    rw [map_add,map_add,map_add] at hm'
    linarith only [hm']
  change A.E (ν * r ^ 2) ≤ _
  nlinarith only [hr,h₁,h₂,h₃,hp',hyp v hv,mul_le_of_le_one_right ht.le ht']

end Kernel
end
end AdjacentPair.Walk

end FileWalkApprox

section FileWalkMix

namespace AdjacentPair.Walk
noncomputable section
variable {α : Type*}

theorem Small.mono {f : α → ℝ} {B C : ℝ} (h : Small f B) (hbc : B ≤ C) : Small f C :=
  fun x => (h x).trans hbc

theorem Small.mul {f g : α → ℝ} {B C : ℝ} (h : Small f B) (h' : Small g C) :
    Small (f * g) (B * C) := by
  intro x
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (h x) (h' x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

theorem box.small {f : α → ℝ} (hf : box f) : Small f 1 :=
  fun x => (abs_of_nonneg (hf.1 x)).trans_le (hf.2 x)

namespace Kernel
variable (A : Kernel α) {ν f V : α → ℝ} {B C ε δ : ℝ}

def term (m : ℕ) (s : List (α → ℝ)) : α → ℝ :=
  (s.map fun g => (A.T ^ (m+m)) g).prod

def complProd (s : List (α → ℝ)) : α → ℝ :=
  (s.map fun g => 1 - g).prod

theorem term_cons (m : ℕ) (f : α → ℝ) (s : List (α → ℝ)) :
    A.term m (f :: s) = (A.T ^ (m+m)) f * A.term m s := by simp [term]

theorem complProd_cons (f : α → ℝ) (s : List (α → ℝ)) :
    complProd (f :: s) = (1 - f) * complProd s := by simp [complProd]

theorem term_small (m : ℕ) {s : List (α → ℝ)} (h : ∀ g ∈ s, Small g C) :
    Small (A.term m s) (C ^ s.length) := by
  induction s with
  | nil => intro x; simp [term]
  | cons f s ih =>
    rw [term_cons,List.length_cons,pow_succ']
    exact (A.small_pow (h f (by simp)) _).mul (ih (by simp_all))

theorem complProd_box {s : List (α → ℝ)} (h : ∀ g ∈ s, box g) : box (complProd s) := by
  induction s with
  | nil => exact box.one
  | cons f s ih =>
    rw [complProd_cons]
    exact (h f (by simp)).compl.mul (ih (fun g hg => h g (by simp [hg])))

def LongTest (V : α → ℝ) (m d : ℕ) (H ε : ℝ) : Prop :=
  ∀ s : List (α → ℝ), s.length ≤ d → (∀ g ∈ s, Small g H) →
    |A.E (V * A.term m s)| ≤ ε

theorem Quadratic.weaken {A : Kernel α} (h : A.Quadratic ν B δ)
    (hn : 0 ≤ ν) (hc : C ≤ B) (he : δ ≤ ε) : A.Quadratic ν C ε := by
  intro g hg
  exact (h g (fun x => (hg x).trans (mul_le_mul_of_nonneg_right hc (hn x)))).trans
    (add_le_add_right he _)

theorem Row.weaken {A : Kernel α} (h : A.Row ν B δ f) (he : δ ≤ ε) : A.Row ν B ε f := by
  obtain ⟨hf,p,hp,h⟩ := h
  exact ⟨hf,p,hp,h.trans he⟩

theorem LongTest.weaken {A : Kernel α} {m d : ℕ} (h : A.LongTest V m d B δ)
    (hc : C ≤ B) (he : δ ≤ ε) : A.LongTest V m d C ε :=
  fun s hs h' => (h s hs fun g hg => (h' g hg).mono hc).trans he

theorem single_error (hν : 0 ≤ ν) (hν' : A.E ν ≤ 2)
    (hv : Dom ν V B) (hf : Small f C) {r : α → ℝ} {t : ℝ}
    (h : A.E (ν * r ^ 2) ≤ t) (_hc : 0 ≤ C) :
    (A.E (V * f * r)) ^ 2 ≤ (B*C) ^ 2 * 2 * t := by
  have hb : Dom ν (V * f) (B*C) := by
    intro x
    rw [Pi.mul_apply, abs_mul,mul_right_comm B]
    exact mul_le_mul (hv x) (hf x) (abs_nonneg _) ((abs_nonneg _).trans (hv x))
  have hn : 0 ≤ A.E (ν * r ^ 2) := A.weight_pos hν _ (fun x => sq_nonneg _)
  exact (A.weight_bound hν hb).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hν' (sq_nonneg _)) h hn (by positivity))

/-- Approximate one row at a time. Earlier approximants need only be bounded at
their own fixed accuracy. Both the later accuracy and the final long-test height
may depend on that bound. -/
theorem extend (j d l : ℕ) {B C ε : ℝ} (hB : 0 < B) (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ ∀ (A : Kernel α) (ν V : α → ℝ),
      0 ≤ ν → (∀ x, 1 ≤ 2 * ν x) → A.E ν ≤ 2 → Dom ν V B →
      A.Quadratic ν H δ → A.LongTest V (2^j) d H δ →
      ∀ s r : List (α → ℝ), r.length = l → s.length + r.length ≤ d →
      (∀ g ∈ s, Small g C) → (∀ g ∈ r, box g ∧ A.Row ν B δ g) →
      |A.E (V * A.term (2^j) s * complProd r)| ≤ ε := by
  induction l generalizing C ε with
  | zero =>
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    refine ⟨C,ε,hc,he,?_⟩
    intro A ν V _ _ _ _ _ hlong s r hr hlen hs _
    have hr' := List.length_eq_zero_iff.mp hr
    subst r
    simpa [complProd] using hlong s (by simpa using hlen) hs
  | succ l ih =>
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    let K := (B * C ^ d) ^ 2 * 2 * (20 + 12 * B)
    have hK : 0 < K := by unfold K; positivity
    let t := min 1 ((ε / 3)^2 / K)
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := min_le_left _ _
    have ht'' : K * t ≤ (ε / 3)^2 := (le_div_iff₀' hK).mp (min_le_right _ _)
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / ((t^2)^(2^j)))
    have hn' : 1 ≤ ((n+n:ℕ):ℝ) * (t^2)^(2^j) := by
      apply (div_le_iff₀ (by positivity : 0 < (t^2)^(2^j))).mp
      exact hn.le.trans (Nat.cast_le.mpr (by omega))
    let C' : ℝ := max C (2^(n+n))
    have hC' : C ≤ C' := le_max_left _ _
    obtain ⟨H,δ,hH,hδ,h⟩ := ih (hC.trans hC') (by positivity : 0 < ε / 3)
    let H' := max H (B + 2 * 2^(n+n))
    let δ' := min δ (t^2)
    refine ⟨H',δ',lt_max_of_lt_left hH,lt_min hδ (by positivity),?_⟩
    intro A ν V hν hν' hν'' hv hq htst s r hr hlen hs hrow
    cases r with
    | nil => simp at hr
    | cons f r =>
      rw [List.length_cons] at hr hlen
      have hr' : r.length = l := by omega
      obtain ⟨_,hf⟩ := hrow f (by simp)
      have hrow' : ∀ g ∈ r, box g ∧ A.Row ν B δ g := fun g hg =>
        ⟨(hrow g (by simp [hg])).1, (hrow g (by simp [hg])).2.weaken (min_le_left _ _)⟩
      obtain ⟨g,hg,he'⟩ := A.approx_error hν hν' hν'' hB.le ht ht' j n hn'
        (hq.weaken hν (le_max_right _ _) (min_le_right _ _)) (hf.weaken (min_le_right _ _))
      have hmain := h A ν V hν hν' hν'' hv
        (hq.weaken hν (le_max_left _ _) (min_le_left _ _))
        (htst.weaken (le_max_left _ _) (min_le_left _ _))
      have hs' : ∀ a ∈ s, Small a C' := fun a ha => (hs a ha).mono hC'
      have hfirst := hmain s r hr' (by omega) hs' hrow'
      have hsecond := hmain (g::s) r hr' (by rw [List.length_cons]; omega)
        (by simpa using And.intro (hg.mono (le_max_right C (2^(n+n)))) hs') hrow'
      have hx : Small (A.term (2^j) s * complProd r) (C^d) := by
        have ht0 := (A.term_small (2^j) hs).mul (complProd_box (fun a ha => (hrow' a ha).1)).small
        rw [mul_one] at ht0
        exact ht0.mono (pow_le_pow_right₀ hC (by omega))
      have hrem := A.single_error hν hν'' hv hx he' (by positivity)
      rw [← mul_assoc ((B * C^d)^2 * 2)] at hrem
      have hrem' := le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ))
        (by positivity : 0 ≤ ε / 3) (show |A.E (V * (A.term (2^j) s * complProd r) *
             (f - (A.T^(2^j+2^j)) g))| ^ 2 ≤ (ε / 3)^2 from by
          rw [sq_abs]
          exact hrem.trans ht'')
      rw [term_cons] at hsecond
      rw [complProd_cons, show
          V * A.term (2^j) s * ((1-f) * complProd r) =
          V * A.term (2^j) s * complProd r -
          V * ((A.T^(2^j+2^j)) g * A.term (2^j) s) * complProd r -
          V * (A.term (2^j) s * complProd r) * (f - (A.T^(2^j+2^j)) g) by ring,
          map_sub, map_sub]
      have h₁ := abs_le.mp hfirst
      have h₂ := abs_le.mp hsecond
      have h₃ := abs_le.mp hrem'
      exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃], by linarith only [h₁,h₂,h₃]⟩

end Kernel
namespace Kernel
variable (A : Kernel α)
variable {ν P : α → ℝ} {B C δ : ℝ}

theorem step_row (hν : ∀ x, 1 ≤ 2 * ν x) (hB : 2 ≤ B) (hδ : 0 ≤ δ)
    {f : α → ℝ} (hf : box f) : A.Row ν B δ (A.T f) := by
  refine ⟨(hf.step A).small,f,?_,by simpa⟩
  intro x
  have hv := hν x
  exact (hf.small x).trans (hv.trans (mul_le_mul_of_nonneg_right hB (by linarith)))

theorem clip_row (hν : 0 ≤ ν) (hB : 2 ≤ B) (hc : 0 < C)
    (hp : 0 ≤ P) (hdom : Dom ν P C) (hflat : A.E (ν * (A.T ν - 1)^2) ≤ δ) :
    A.Row ν B δ (1 - A.leftTest P C) := by
  let p := C⁻¹ • P
  have hpν : p ≤ ν := by
    intro x
    change C⁻¹ * P x ≤ ν x
    exact (inv_mul_le_iff₀ hc).mpr ((le_abs_self _).trans (hdom x))
  refine ⟨(A.leftTest_box hp hc).compl.small,p,?_,?_⟩
  · intro x
    have h : 0 ≤ p x := mul_nonneg (inv_nonneg.mpr hc.le) (hp x)
    rw [abs_of_nonneg h]
    exact (hpν x).trans (le_mul_of_one_le_left (hν x) (by linarith))
  · apply le_trans _ hflat
    apply A.mono
    intro x
    have hu : A.T P x / C ≤ A.T ν x := by
      rw [div_eq_inv_mul]
      simpa only [p,map_smul,Pi.smul_apply,smul_eq_mul] using A.tmono hpν x
    simp only [p,leftTest,map_smul,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,
      Pi.sub_apply,Pi.one_apply,sub_sub_cancel,← div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (hν x)
    rcases le_total C (A.T P x) with h|h
    · rw [min_eq_left h,div_self hc.ne']
      have h₁ := (one_le_div hc).mpr h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ A.T ν x + A.T P x / C - 2 by linarith)]
    · rw [min_eq_right h,sub_self,zero_pow (by decide : 2 ≠ (0:ℕ))]
      exact sq_nonneg _

theorem complProd_replicate (n : ℕ) (f : α → ℝ) :
    complProd (List.replicate n f) = (1 - f) ^ n := by
  induction n with
  | zero => simp [complProd]
  | succ n ih => rw [List.replicate_succ,complProd_cons,ih,pow_succ']

theorem single_test (n k j : ℕ) {ε : ℝ} (hB : 2 ≤ B) (he : 0 < ε) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ ∀ (A : Kernel α) (ν V P : α → ℝ) (C : ℝ),
      0 ≤ ν → (∀ x, 1 ≤ 2 * ν x) → A.E ν ≤ 2 → Dom ν V B →
      A.Quadratic ν H δ → A.LongTest V (2^j) (n+k) H δ →
      0 < C → 0 ≤ P → Dom ν P C → A.E (ν * (A.T ν - 1)^2) ≤ δ →
      |A.E (V * A.test P C n k)| ≤ ε := by
  obtain ⟨H,δ,hH,hδ,h⟩ := extend (α := α) j (n+k) (n+k)
    (show 0 < B by linarith) (show (1:ℝ) ≤ 1 by rfl) he
  refine ⟨H,δ,hH,hδ,?_⟩
  intro A ν V P C hν hν' hν'' hv hq ht hc hp hdom hflat
  let z := 1 - A.leftTest P C
  let w := A.T ((A.leftTest P C)^n)
  let r := List.replicate n z ++ List.replicate k w
  have hlen : r.length = n+k := by simp [r]
  have hf := A.leftTest_box hp hc
  have hr : ∀ f ∈ r, box f ∧ A.Row ν B δ f := by
    intro f hfr
    rcases List.mem_append.mp hfr with h|h
    · obtain rfl := (List.mem_replicate.mp h).2
      exact ⟨hf.compl,A.clip_row hν hB hc hp hdom hflat⟩
    · obtain rfl := (List.mem_replicate.mp h).2
      exact ⟨(hf.pow n).step A, A.step_row hν' hB hδ.le (hf.pow n)⟩
  have htest := h A ν V hν hν' hν'' hv hq ht [] r hlen (by simp [hlen]) (by simp) hr
  have hr' : complProd r = A.test P C n k := by
    unfold r
    rw [show ∀ r s : List (α → ℝ), complProd (r ++ s) = complProd r * complProd s by
      intros; simp [complProd], complProd_replicate, complProd_replicate]
    unfold z
    rw [sub_sub_cancel]
    rfl
  simpa [hr',term] using htest

/-- The degree of the product precedes the number of smoothing steps. Once
those steps are fixed only a finite accuracy and height are needed. -/
theorem obstruction {γ η : ℝ} (hB : 2 ≤ B) (hc : 0 < C) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ d : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
      ∀ (A : Kernel α) (ν V P : α → ℝ),
        0 ≤ ν → (∀ x, 1 ≤ 2 * ν x) → A.E ν ≤ 2 →
        A.Quadratic ν H δ → A.E (ν * (A.T ν - 1)^2) ≤ δ →
        Dom ν (V - fun _ => γ) B →
        A.LongTest (V - fun _ => γ) (2^j) d H δ →
        0 ≤ P → Dom ν P C → (∀ x, P x ≠ 0 → A.T P x = 0) →
        1 - δ ≤ A.E (A.T 1) → 1 - δ ≤ A.E P → γ - δ ≤ A.E V →
        A.E (fun x => |V x - P x|) ≤ 1 - η → False := by
  let ε := (η / 4) / (4 + γ)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (γ / (η / 4))
  obtain ⟨n,hn⟩ := exists_nat_gt ((2 * k * C) / (η / 4))
  have hk' : γ / ((k:ℝ)+1) < η / 4 := by
    apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
    exact (div_lt_iff₀' (by positivity : 0 < η / 4)).mp (by linarith only [hk])
  have hn' : 2 * k * (C / ((n:ℝ)+1)) < η / 4 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    exact (div_lt_iff₀' (by positivity : 0 < η / 4)).mp (by linarith only [hn])
  have hn0 : 0 < n := by
    have : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  refine ⟨n+k,fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,h⟩ := single_test (α := α) n k j hB he
  refine ⟨H,min δ ε,hH,lt_min hδ he,?_⟩
  intro A ν V P hν hν' hν'' hq hflat hv ht hp hdom hmiss hunit hP hV hd
  have hδ' := min_le_left δ ε
  have hε' := min_le_right δ ε
  have ht' := h A ν (V - fun _ => γ) P C hν hν' hν'' hv
    (hq.weaken hν le_rfl hδ') (ht.weaken le_rfl hδ') hc hp hdom (hflat.trans hδ')
  rw [sub_mul, map_sub, show (fun _ : α => γ) * A.test P C n k =
      γ • A.test P C n k by ext; rfl, map_smul, smul_eq_mul] at ht'
  have hh := A.barrier (V := V) (η := η) (ε := ε) hp hc hmiss n k hn0 hγ.le
    (by linarith only [hunit,hε']) (by linarith only [hP,hε'])
    (by linarith only [hV,hε']) (by linarith only [(abs_le.mp ht').2]) hd
  have hε : (4 + γ) * ε = η / 4 := by unfold ε; field_simp
  linarith only [hh,hε,hn',hk',hη]

end Kernel
end
end AdjacentPair.Walk

end FileWalkMix
