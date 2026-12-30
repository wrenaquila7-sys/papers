import Corner
import Endpoints

/-! Costs in Section 7. A CellExpr is a finite expression in enclosed
functions. Multipliers are nonnegative and all minima are nonempty. -/
noncomputable section
namespace P6

def scale : ℝ := 2^21

theorem scale_pos : 0 < scale := by norm_num [scale]

inductive CellExpr where
  | model (M : Model)
  | add (A B : CellExpr)
  | mul (c : ℝ) (hc : 0 ≤ c) (A : CellExpr)
  | min (A B : CellExpr)

namespace CellExpr

/-- Evaluate each leaf at its lower enclosure at the original point. -/
def low : CellExpr → Point → ℝ
  | .model M, s => M.eval s - M.ε
  | .add A B, s => A.low s + B.low s
  | .mul c _ A, s => c * A.low s
  | .min A B, s => Min.min (A.low s) (B.low s)

/-- Flatten each leaf, taking minima at the evaluation point. -/
def flat : CellExpr → Point → ℝ
  | .model M, s => M.flat s
  | .add A B, s => A.flat s + B.flat s
  | .mul c _ A, s => c * A.flat s
  | .min A B, s => Min.min (A.flat s) (B.flat s)

variable (A : CellExpr)

theorem mean_le {Ω : Type} [Fintype Ω] {p : Law Ω} {S : Ω → Point} {s : Point}
    (hc : cube s) (hm : Moments p S s) :
    p.mean (fun ω => A.flat (S ω)) ≤ A.low s := by
  induction A with
  | model M =>
    simp only [flat, low, M.mean_flat hm]
    exact M.lower_enclosure hc
  | add A B ha hb =>
    simp only [flat, low, p.add]
    exact add_le_add ha hb
  | mul c h A ha =>
    simp only [flat, low, p.mul]
    exact mul_le_mul_of_nonneg_left ha h
  | min A B ha hb =>
    simp only [flat, low]
    exact le_min ((p.mono fun _ => min_le_left _ _).trans ha)
      ((p.mono fun _ => min_le_right _ _).trans hb)

theorem midpoint {x y s : Point} (h : ∀ j, ¬angular j → x j = y j)
    (he : (1/2 : ℝ) • x + (1/2 : ℝ) • y = s) :
    (A.flat x + A.flat y) / 2 ≤ A.flat s := by
  induction A with
  | model M =>
    simp only [flat]
    have hm := M.affine_flat x y h (1/2) (1/2) (by norm_num)
    rw [he] at hm
    linarith
  | add A B ha hb => simp only [flat]; linarith
  | mul c h A ha =>
    simp only [flat]
    linarith [mul_le_mul_of_nonneg_left ha h]
  | min A B ha hb =>
    simp only [flat]
    apply le_min
    · linarith [min_le_left (A.flat x) (B.flat x), min_le_left (A.flat y) (B.flat y)]
    · linarith [min_le_right (A.flat x) (B.flat x), min_le_right (A.flat y) (B.flat y)]

/-- The leaves here represent the original enclosed quantities. A final
  comparison with c can absorb any preliminary lower bound for the cost. -/
inductive Value (s : Point) : CellExpr → ℝ → Prop where
  | model (M : Model) (y : ℝ) (he : |y - M.eval s| ≤ M.ε) : Value s (.model M) y
  | add {A B : CellExpr} {y z : ℝ} (a : Value s A y) (b : Value s B z) : Value s (.add A B) (y+z)
  | mul {A : CellExpr} {y : ℝ} (c : ℝ) (hc : 0 ≤ c) (a : Value s A y) : Value s (.mul c hc A) (c*y)
  | min {A B : CellExpr} {y z : ℝ} (a : Value s A y) (b : Value s B z) :
      Value s (.min A B) (Min.min y z)

theorem low_le {A : CellExpr} {s : Point} {v : ℝ} (h : Value s A v) : A.low s ≤ v := by
  induction h with
  | model M y he => simp only [low]; linarith [(abs_le.mp he).1]
  | add _ _ h₁ h₂ => exact add_le_add h₁ h₂
  | mul c hc _ h₁ => exact mul_le_mul_of_nonneg_left h₁ hc
  | min _ _ h₁ h₂ => exact min_le_min h₁ h₂

end CellExpr

def Corner (s : Point) := ∀ j, s j = -1 ∨ s j = 1

def Discrete (s : Point) := ∀ j, s j = -1 ∨ s j = 1 ∨ (angular j ∧ s j = 0)

/-- Resolve all midpoint entries in opposite directions on the two calls.
Any fixed sign pattern works. Nonzero entries are unchanged. -/
def resolve (s : Point) (signs : J → Bool) (b : Bool) : Point :=
  fun j => if s j = 0 then endpoint (if b then signs j else !(signs j)) else s j

theorem resolve_corner {s : Point} (h : Discrete s) (v : J → Bool) (b : Bool) :
    Corner (resolve s v b) := by
  intro j
  have he : ∀ b, endpoint b = -1 ∨ endpoint b = 1 := by
    intro b
    cases b <;> simp [endpoint]
  rcases h j with e | e | ⟨_,e⟩ <;> simp [resolve, e, he]

theorem resolve_pair {s : Point} (h : Discrete s) (v : J → Bool) :
    (∀ j, ¬angular j → resolve s v true j = resolve s v false j) ∧
    (1/2 : ℝ) • resolve s v true + (1/2 : ℝ) • resolve s v false = s := by
  constructor
  · intro j hj
    rcases h j with e | e | ⟨a,_⟩
    · simp [resolve, e]
    · simp [resolve, e]
    · exact (hj a).elim
  · funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, resolve]
    by_cases hz : s j = 0
    · cases e : v j <;> norm_num [hz, e, endpoint]
    · simp only [hz, ↓reduceIte]
      ring

def cornerCost (A : CellExpr) (s : Point) : ℤ := ⌊scale * A.flat s⌋

def kappa (A : CellExpr) (v : J → Bool) (s : Point) : ℤ :=
  ⌊((cornerCost A (resolve s v true) : ℝ) + cornerCost A (resolve s v false)) / 2⌋

theorem kappa_corner (A : CellExpr) (v : J → Bool) {s : Point} (h : Corner s) :
    kappa A v s = cornerCost A s := by
  have hr : ∀ b, resolve s v b = s := by
    intro b
    funext j
    rcases h j with e | e <;> simp [resolve, e]
  unfold kappa
  rw [hr, hr, show ((cornerCost A s : ℝ) + cornerCost A s) / 2 = cornerCost A s by ring,
    Int.floor_intCast]

theorem kappa_bound (A : CellExpr) (v : J → Bool) {s : Point} (h : Discrete s) :
    (kappa A v s : ℝ) ≤ scale * A.flat s := by
  obtain ⟨ha,hb⟩ := resolve_pair h v
  have hm := mul_le_mul_of_nonneg_left (A.midpoint ha hb) scale_pos.le
  unfold kappa cornerCost
  apply (Int.floor_le _).trans
  linarith [Int.floor_le (scale * A.flat (resolve s v true)),
    Int.floor_le (scale * A.flat (resolve s v false))]

def stateCost (A : CellExpr) (v : Point → J → Bool) (s : Point) := kappa A (v s) s

/-- Single-member expectation inequality, without feasibility of corners. -/
theorem member_expect {Ω : Type} [Fintype Ω] {p : Law Ω} {S : Ω → Point}
    {s : Point} {c : ℝ} (A : CellExpr) (v : Point → J → Bool) (hc : cube s) (hm : Moments p S s)
    (hs : ∀ ω, Discrete (S ω)) (hl : A.low s ≤ c) :
    p.mean (fun ω => (stateCost A v (S ω) : ℝ)) ≤ scale * c := by
  apply (p.mono (g := fun ω => scale * A.flat (S ω)) fun ω => kappa_bound A _ (hs ω)).trans
  rw [p.mul]
  exact mul_le_mul_of_nonneg_left ((A.mean_le hc hm).trans hl) scale_pos.le

end P6
