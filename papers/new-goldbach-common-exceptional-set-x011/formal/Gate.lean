import CapTransfer

namespace AdjacentPair.Walk.Kernel
open scoped Classical
noncomputable section
variable {α : Type*} {B C γ e η : ℝ}

/-- The degree is chosen before the fine walk level. The correlation bound is
    uniform in the domination constant. -/
theorem clipped_gate (hB : 2 ≤ B) (hg : 0 < γ) (hC : γ ≤ C) (he : 0 < e) :
    ∃ d : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
    ∀ (A : Kernel α) (ν V P : α → ℝ),
      Inputs A ν (V - fun _ => γ) P B C j d H δ →
      1 - δ ≤ A.E (A.T 1) → 1 - δ ≤ A.E P →
      A.E (fun x => |V x - P x|) ≤ 1 - η →
      γ * (η - (3 + γ)*e) ≤ A.E (P * A.T P) := by
  obtain ⟨m,hm⟩ := cap_transfer (α := α) hB hg hC he
  refine ⟨max 1 m, fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,hf⟩ := hm j
  obtain ⟨L,ε,hL,hε,hg'⟩ := extend (α := α) j 1 1
    (show 0 < B by linarith) (show (1:ℝ) ≤ 1 by rfl) he
  refine ⟨max H L,min e (min δ ε),lt_max_of_lt_left hH,lt_min he (lt_min hδ hε),?_⟩
  intro A ν V P z esc mass cost
  have hh := hf A ν _ P (z.weaker (le_max_right _ _) (le_max_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)))
  have u := z.weaker (le_max_left _ _) (le_max_right _ _)
    ((min_le_right _ _).trans (min_le_right _ _))
  have q := A.low_box (P := P) (γ := γ)
  have hq := hg' A ν _ u.nn u.lb u.av u.col u.quad u.long [] [A.T (A.low P γ)]
    rfl (by simp) (by simp) (by
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨q.step A,A.step_row u.lb hB hε.le q⟩)
  have ble := sub_le_sub_left (min_le_left e (min δ ε)) 1
  exact A.two_tests z.pp hg (ble.trans esc) (ble.trans mass) cost hh
      (by simpa only [term,complProd,List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,
        mul_one] using hq)

theorem clipped_obstruction {c : ℝ} (hB : 2 ≤ B) (hg : 0 < γ) (hC : γ ≤ C)
    (hc : c < γ * η) :
    ∃ d : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
    ∀ (A : Kernel α) (ν V P : α → ℝ),
      Inputs A ν (V - fun _ => γ) P B C j d H δ →
      1 - δ ≤ A.E (A.T 1) → 1 - δ ≤ A.E P →
      A.E (fun x => |V x - P x|) ≤ 1 - η →
      c < A.E (P * A.T P) := by
  let t := (γ * η - c) / (2 * γ * (3 + γ))
  have ht : 0 < t := div_pos (sub_pos.mpr hc) (by positivity)
  have hs : 2 * γ * (3 + γ) * t = γ * η - c := mul_div_cancel₀ _ (by positivity)
  have hlt : c < γ * (η - (3 + γ) * t) := by linarith only [hs,hc]
  obtain ⟨d,hd⟩ := clipped_gate (α := α) (η := η) hB hg hC ht
  refine ⟨d,fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,h⟩ := hd j
  exact ⟨H,δ,hH,hδ,fun A ν V P z esc mass cost => hlt.trans_le (h A ν V P z esc mass cost)⟩

end
end AdjacentPair.Walk.Kernel
#print axioms AdjacentPair.Walk.Kernel.clipped_obstruction
