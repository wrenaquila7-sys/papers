import Link

/-! Dot products with the two face normals are, up to opposite factors,
the two varying barycentric coordinates in a transverse section. -/
noncomputable section
namespace BCC
open Real InnerProductGeometry
open scoped RealInnerProductSpace Classical

def sector (t : Tet) (p q X Y : E) : Prop :=
  X ≠ 0 ∧ Y ≠ 0 ∧ ⟪X,q-p⟫ = 0 ∧ ⟪Y,q-p⟫ = 0 ∧ angle X Y = cornerAngle t p ∧
  ∀ d, ⟪X,d⟫ ≠ 0 → ⟪Y,d⟫ ≠ 0 → transverse t p q d ∧
    hit t p q d + hit t p q (-d) = if ⟪X,d⟫ * ⟪Y,d⟫ < 0 then 1 else 0

private lemma swapsign (u v w : E) : ⟪cross u w,v⟫ = -⟪cross u v,w⟫ := by
  have h := cross_orth_right u (v+w)
  rw [cross_add, inner_add_left, inner_add_right, inner_add_right,
    cross_orth_right, cross_orth_right] at h
  linarith

private lemma test_sign {a b k : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0) :
    (if 0 ≤ a ∧ 0 ≤ b then (1:ℝ) else 0) + (if 0 ≤ -a ∧ 0 ≤ -b then 1 else 0) =
    if b*k * (a*(-k)) < 0 then 1 else 0 := by
  have e : b*k * (a*(-k)) < 0 ↔ 0 < a*b := by
    rw [show b*k * (a*(-k)) = -(a*b*k^2) by ring, neg_lt_zero,
      mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hk)]
  rw [if_congr e rfl rfl]
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h' <;>
    simp [mul_pos_iff, h, h', h.le, h'.le, h.not_gt, h'.not_gt, h.not_ge, h'.not_ge]

private lemma raw_sector {t : Tet} {p q : E} (i j k l : Fin 4)
    (hpq : (p = t.points i ∧ q = t.points j) ∨ (p = t.points j ∧ q = t.points i))
    (hother : ∀ m, (t.points m ≠ p ∧ t.points m ≠ q) ↔ m = k ∨ m = l)
    (hsum : ∀ f : Fin 4 → E, ∑ m, f m = f i + f j + f k + f l)
    (ht : 0 < tetVol (t.points i) (t.points j) (t.points k) (t.points l))
    (ha : dihedral (t.points i) (t.points j) (t.points k) (t.points l) = cornerAngle t p) :
    ∃ X Y, sector t p q X Y := by
  let u := t.points j - t.points i
  let v := t.points k - t.points i
  let w := t.points l - t.points i
  let X := cross u v
  let Y := cross u w
  let K := ⟪X,w⟫
  have hK : K ≠ 0 := by
    change 0 < |K| / 6 at ht
    exact abs_pos.mp (by linarith)
  have hy : ⟪Y,v⟫ = -K := swapsign _ _ _
  have hx' : X ≠ 0 := fun h => hK (by unfold K; rw [h,inner_zero_left])
  have hy' : Y ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hy
    exact hK (by linarith)
  have hperp (Z : E) (hz : ⟪Z,u⟫ = 0) : ⟪Z,q-p⟫ = 0 := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hz
    · rw [← neg_sub, inner_neg_right, hz, neg_zero]
  refine ⟨X,Y,hx',hy',hperp X (cross_orth_left _ _),hperp Y (cross_orth_left _ _),ha,?_⟩
  have he (d : E) : enters t p q d ↔ 0 ≤ delta t k d ∧ 0 ≤ delta t l d := by
    constructor
    · intro h
      exact ⟨(and_imp.mpr (h k)) ((hother k).mpr (.inl rfl)),
        (and_imp.mpr (h l)) ((hother l).mpr (.inr rfl))⟩
    · rintro h m h₁ h₂
      rcases (hother m).mp ⟨h₁,h₂⟩ with rfl | rfl
      · exact h.1
      · exact h.2
  intro d hd hd'
  have e := delta_expand t (t.points i) d
  rw [hsum, sub_self, smul_zero, zero_add] at e
  change delta t j d • u + delta t k d • v + delta t l d • w = d at e
  have e₁ : ⟪X,d⟫ = delta t l d * K := by
    conv_lhs => rw [← e]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, show ⟪X,u⟫ = 0 from cross_orth_left _ _,
      show ⟪X,v⟫ = 0 from cross_orth_right _ _, mul_zero, mul_zero, zero_add, zero_add]
  have e₂ : ⟪Y,d⟫ = delta t k d * (-K) := by
    conv_lhs => rw [← e]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, show ⟪Y,u⟫ = 0 from cross_orth_left _ _,
      show ⟪Y,w⟫ = 0 from cross_orth_right _ _, hy, mul_zero, mul_zero, zero_add, add_zero]
  rw [e₁] at hd
  rw [e₂] at hd'
  have hk := left_ne_zero_of_mul hd'
  have hl := left_ne_zero_of_mul hd
  constructor
  · intro m h₁ h₂
    rcases (hother m).mp ⟨h₁,h₂⟩ with rfl | rfl
    · exact hk
    · exact hl
  · rw [hit,hit,he,he,map_neg,map_neg,e₁,e₂]
    convert test_sign hk hl hK using 1
    congr 2

theorem sector_exists {t : Tet} {p q : E} (hm : marked t p q) : ∃ X Y, sector t p q X Y := by
  have ht : 0 < tetVol (t.points 0) (t.points 1) (t.points 2) (t.points 3) :=
    (tet_volume t) ▸ t.volume_pos
  have ht' : 0 < tetVol (t.points 2) (t.points 3) (t.points 0) (t.points 1) := by
    rw [tetVol_eq] at ht ⊢
    rw [cross_swap (t.points 1 - t.points 0), ← neg_sub (t.points 2 + t.points 3),
      inner_neg_left, inner_neg_right, neg_neg]
    exact ht
  have inj := t.independent.injective
  rcases hm with h | h
  · refine raw_sector (t := t) 0 1 2 3 (.inl h) ?_ Fin.sum_univ_four ht ?_
    · intro m; rw [h.1,h.2]; fin_cases m <;> norm_num [inj.eq_iff]
    · simp [cornerAngle,h.1]
  · rcases h with h | h
    · refine raw_sector (t := t) 0 1 2 3 (.inr h) ?_ Fin.sum_univ_four ht ?_
      · intro m; rw [h.1,h.2]; fin_cases m <;> norm_num [inj.eq_iff]
      · simp [cornerAngle,h.1]
    · refine raw_sector (t := t) 2 3 0 1 h ?_ ?_ ht' ?_
      · intro m; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> fin_cases m <;> norm_num [inj.eq_iff]
      · intro f; rw [Fin.sum_univ_four]; abel
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [cornerAngle,inj.eq_iff]

end BCC
