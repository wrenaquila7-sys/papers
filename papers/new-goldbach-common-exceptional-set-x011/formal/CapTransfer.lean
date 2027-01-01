import Clip

namespace AdjacentPair.Walk.Kernel
open scoped Classical
noncomputable section
variable {α : Type*} {B C γ e : ℝ} {A : Kernel α} {ν V P : α → ℝ}

structure Inputs (A : Kernel α) (ν V P : α → ℝ) (B C : ℝ) (j d : ℕ) (H δ : ℝ) : Prop where
  nn : 0 ≤ ν
  lb : ∀ x, 1 ≤ 2 * ν x
  av : A.E ν ≤ 2
  col : Dom ν V B
  quad : A.Quadratic ν H δ
  long : A.LongTest V (2^j) d H δ
  pp : 0 ≤ P
  prime : Dom ν P C
  flat : A.E (ν * (A.T ν - 1)^2) ≤ δ

theorem Inputs.weaker {j m d : ℕ} {H L δ ε : ℝ}
    (h : Inputs A ν V P B C j d H δ)
    (hm : m ≤ d) (hL : L ≤ H) (he : δ ≤ ε) : Inputs A ν V P B C j m L ε :=
  ⟨h.nn,h.lb,h.av,h.col,h.quad.weaken h.nn hL he,
   fun s hs hp => (h.long.weaken hL he) s (hs.trans hm) hp,
   h.pp,h.prime,h.flat.trans he⟩

def Transfers (α : Type*) (B C : ℝ) (f : ℝ → ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ d : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
  ∀ (A : Kernel α) (ν V P : α → ℝ), Inputs A ν V P B C j d H δ →
    |A.E (V * (fun x => f (A.leftTest P C x)))| ≤ e

theorem poly_transfer (hB : 2 ≤ B) (hC : 0 < C) (p : Polynomial ℝ) :
    Transfers α B C (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro e he
    obtain ⟨d,hd⟩ := hp _ (half_pos he)
    obtain ⟨m,hm⟩ := hq _ (half_pos he)
    refine ⟨max d m, fun j => ?_⟩
    obtain ⟨H,δ,hH,hδ,hu⟩ := hd j
    obtain ⟨L,ε,hL,hε,hv⟩ := hm j
    refine ⟨max H L,min δ ε,lt_max_of_lt_left hH,lt_min hδ hε,?_⟩
    intro A ν V P a
    have h₁ := hu A ν V P (a.weaker (le_max_left _ _) (le_max_left _ _) (min_le_left _ _))
    have h₂ := hv A ν V P (a.weaker (le_max_right _ _) (le_max_right _ _) (min_le_right _ _))
    rw [show (fun x => (p+q).eval (A.leftTest P C x)) =
        (fun x => p.eval (A.leftTest P C x)) + (fun x => q.eval (A.leftTest P C x))
        by ext; simp,mul_add,map_add]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves e))
  | monomial n a =>
    intro e he
    have h : 0 < |a| + 1 := by positivity
    refine ⟨n,fun j => ?_⟩
    obtain ⟨H,δ,hH,hδ,hf⟩ := single_test (α := α) n 0 j hB (div_pos he h)
    refine ⟨H,δ,hH,hδ,?_⟩
    intro A ν V P z
    have hw := hf A ν V P C z.nn z.lb z.av z.col z.quad z.long hC z.pp z.prime z.flat
    rw [show (fun x => (Polynomial.monomial n a).eval (A.leftTest P C x)) =
        a • A.test P C n 0 by ext; simp [test,Polynomial.eval_monomial],
        mul_smul_comm,map_smul,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg a)).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_pos he h).le).trans_eq
        (mul_div_cancel₀ e h.ne'))

theorem cap_transfer (hB : 2 ≤ B) (hg : 0 < γ) (hC : γ ≤ C) (he : 0 < e) :
    ∃ d : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
    ∀ (A : Kernel α) (ν V P : α → ℝ), Inputs A ν V P B C j d H δ →
      |A.E (V * A.cap P γ)| ≤ e := by
  have hb : 0 < B := by linarith
  have hc := hg.trans_le hC
  let f : ℝ → ℝ := fun t => min 1 ((C * (1-t))/γ)
  have hf : Continuous f := by unfold f;fun_prop
  let τ := e/(4*B)
  have ht : 0 < τ := by unfold τ;positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn τ ht
  obtain ⟨d,hd⟩ := poly_transfer (α := α) hB hc p _ (half_pos he)
  refine ⟨d,fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,h⟩ := hd j
  refine ⟨H,δ,hH,hδ,?_⟩
  intro A ν V P z
  let g : α → ℝ := fun x => p.eval (A.leftTest P C x)
  have err (x : α) : |g x - A.cap P γ x| ≤ τ := by
    have ht' := A.leftTest_box z.pp hc
    have hh := (hp (A.leftTest P C x) ⟨ht'.1 x,ht'.2 x⟩).le
    have eq : f (A.leftTest P C x) = A.cap P γ x := by
      unfold f leftTest cap
      rw [sub_sub_cancel,mul_div_cancel₀ _ hc.ne']
      rcases le_total C (A.T P x) with h₁ | h₁
      · rw [min_eq_left h₁,min_eq_left ((one_le_div hg).mpr hC),
          min_eq_left ((one_le_div hg).mpr (hC.trans h₁))]
      · rw [min_eq_right h₁]
    rw [eq] at hh
    exact hh
  have ha : |A.E (V * (g - A.cap P γ))| ≤ e/2 := by
    have aux : |A.E (V * (g - A.cap P γ))| ≤ A.E ((τ*B) • ν) := by
      apply A.mul_le
      intro x
      rw [Pi.mul_apply,Pi.sub_apply,abs_mul,Pi.smul_apply,smul_eq_mul]
      exact (mul_le_mul (z.col x) (err x) (abs_nonneg _) (mul_nonneg hb.le (z.nn x))).trans_eq
        (by ring)
    rw [map_smul,smul_eq_mul] at aux
    refine aux.trans ((mul_le_mul_of_nonneg_left z.av (mul_pos ht hb).le).trans_eq ?_)
    unfold τ
    field_simp
    ring
  have hh : |A.E (V*g)| ≤ e/2 := h A ν V P z
  rw [mul_sub,map_sub] at ha
  exact abs_le.mpr ⟨by linarith only [abs_le.mp ha,abs_le.mp hh],
    by linarith only [abs_le.mp ha,abs_le.mp hh]⟩

end
end AdjacentPair.Walk.Kernel
#print axioms AdjacentPair.Walk.Kernel.cap_transfer
