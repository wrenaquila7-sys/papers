import WalkCore

/- Two bounded tests for the platform's symmetric substochastic kernel. -/
namespace AdjacentPair.Walk.Kernel
open scoped Classical
noncomputable section
variable {α : Type*} (A : Kernel α) {P V : α → ℝ} {γ ε η : ℝ}

def cap (P : α → ℝ) (γ : ℝ) : α → ℝ := fun x => min 1 (A.T P x / γ)
def low (P : α → ℝ) (γ : ℝ) : α → ℝ := fun x => if A.T P x < γ then 1 else 0

theorem cap_box (hp : 0 ≤ P) (hg : 0 < γ) : box (A.cap P γ) :=
  ⟨fun x => le_min zero_le_one (div_nonneg (A.preserve _ hp x) hg.le),
    fun _ => min_le_left _ _⟩

theorem low_box : box (A.low P γ) := by
  constructor <;> intro x <;> simp only [low,Pi.one_apply,Pi.zero_apply] <;>
    split <;> norm_num

theorem two_tests (hp : 0 ≤ P) (hg : 0 < γ)
    (he : 1 - ε ≤ A.E (A.T 1)) (hm : 1 - ε ≤ A.E P)
    (hd : A.E (fun x => |V x - P x|) ≤ 1 - η)
    (hh : |A.E ((V - fun _ => γ) * A.cap P γ)| ≤ ε)
    (hq : |A.E ((V - fun _ => γ) * (1 - A.T (A.low P γ)))| ≤ ε) :
    γ * (η - (3 + γ)*ε) ≤ A.E (P * A.T P) := by
  let g := A.low P γ
  let h := A.cap P γ
  let q := 1 - A.T g
  have gb : box g := A.low_box
  have hb : box h := A.cap_box hp hg
  have qb : box q := (gb.step A).compl
  have loss : A.E g - A.E (A.T g) ≤ ε := by
    have h₁ : g * (1 - A.T 1) ≤ 1 - A.T 1 := fun x =>
      mul_le_of_le_one_left (sub_nonneg.mpr (A.subunit x)) (gb.2 x)
    have h₂ := A.mono h₁
    rw [mul_sub,map_sub,map_sub,A.symm g 1,mul_one,mul_one,A.normalized] at h₂
    linarith only [h₂, he]
  have key : γ * A.E h = γ - γ * A.E g + A.E (P * A.T g) := by
    have eq : γ • h = γ • (1 - g) + A.T P * g := by
      ext x
      simp only [h,cap,g,low,Pi.smul_apply,Pi.one_apply,Pi.mul_apply,Pi.add_apply,
        Pi.sub_apply,smul_eq_mul]
      split
      · next hx =>
        rw [min_eq_right ((div_le_one hg).mpr hx.le)]
        field_simp
        ring
      · next hx =>
        rw [min_eq_left ((one_le_div hg).mpr (not_lt.mp hx))]
        ring
    have h₁ := congrArg A.E eq
    rw [map_smul,map_add,map_smul,map_sub,A.normalized,smul_eq_mul,
      smul_eq_mul,← A.symm P g] at h₁
    linarith only [h₁]
  have gap : A.E ((V-P) * (h-q)) ≤ 1 - η := by
    refine le_trans (A.mono ?_) hd
    intro x
    rw [Pi.mul_apply,Pi.sub_apply,Pi.sub_apply]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [show 0 ≤ h x from hb.1 x,show q x ≤ 1 from qb.2 x],
      by linarith only [show 0 ≤ q x from qb.1 x,show h x ≤ 1 from hb.2 x]⟩
  have transfer (w : α → ℝ) (hw : |A.E ((V - fun _ => γ) * w)| ≤ ε) :
      |A.E (V * w) - γ * A.E w| ≤ ε := by
    rw [sub_mul,show (fun _ : α => γ) * w = γ • w by ext; rfl,
      map_sub,map_smul,smul_eq_mul] at hw
    exact hw
  have qeq : A.E (P*q) = A.E P - A.E (P * A.T g) := by rw [show q=1-A.T g from rfl,mul_sub,mul_one,map_sub]
  have qavg : A.E q = 1 - A.E (A.T g) := by rw [show q=1-A.T g from rfl,map_sub,A.normalized]
  rw [sub_mul,mul_sub V h q,mul_sub P h q,map_sub,map_sub,map_sub] at gap
  have lower : η - (3 + γ) * ε ≤ A.E (P * h) := by
    linarith only [hm,key,gap,qeq,(abs_le.mp (transfer h hh)).1,
      (abs_le.mp (transfer q hq)).2,mul_le_mul_of_nonneg_left loss hg.le,
      congrArg (fun z => γ*z) qavg]
  have le : γ • (P*h) ≤ P * A.T P := by
    intro x
    change γ * (P x * h x) ≤ P x * A.T P x
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    rw [mul_comm]
    exact (le_div_iff₀ hg).mp (min_le_right _ _)
  have bound := A.mono le
  rw [map_smul,smul_eq_mul] at bound
  exact (mul_le_mul_of_nonneg_left lower hg.le).trans bound

end
end AdjacentPair.Walk.Kernel
#print axioms AdjacentPair.Walk.Kernel.two_tests
