import Thin

namespace AdjacentPair.Shares.Fixed
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
variable {n d : ℕ}

theorem step_gap {i j : ℕ} (h : i < j) : margin ≤ (j:ℝ)*margin - i*margin := by
  have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right h' margin_pos.le]

/-- A direction parallel to the simplex. -/
theorem direction (e : Fin n ↪o Fin (d+1)) (hn : n ≤ 4) (h : n < d+1) :
    ∃ v : Fin d → ℝ, (∀ j, -4 ≤ v j ∧ v j ≤ 1) ∧ |∑ j, v j| ≤ 8 ∧
      ∀ z i l, complete (advance v z i) (e l) = complete z (e l) + i*margin := by
  obtain ⟨a,ha⟩ : ∃ a : Fin (d+1), ∀ l, e l ≠ a := by
    by_contra! hh
    have := Fintype.card_le_of_surjective e hh
    simp only [Fintype.card_fin] at this
    omega
  let w (j : Fin (d+1)) : ℝ :=
    (if j ∈ univ.map e.toEmbedding then 1 else 0) - if j = a then (n:ℝ) else 0
  have hw : ∑ j, w j = 0 := by simp [w,sum_sub_distrib,card_image_of_injective _ e.injective]
  have hw1 (l) : w (e l) = 1 := by
    have he : e l ∈ univ.map e.toEmbedding := mem_map.mpr ⟨l,mem_univ _,rfl⟩
    simp only [w,he,ha,ite_true,ite_false,sub_zero]
  let v := fun j : Fin d => w j.castSucc
  refine ⟨v,?_,?_,?_⟩
  · intro j
    have h' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
    dsimp [v,w]
    split_ifs <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [Fin.sum_univ_castSucc] at hw
    have h1 : ∑ j, v j = -w (Fin.last d) := eq_neg_of_add_eq_zero_left hw
    rw [h1,abs_neg]
    have h' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
    unfold w
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  intro z i l
  have hh (j : Fin (d+1)) : complete (advance v z i) j =
      complete z j + (i*margin)*w j := by
    induction j using Fin.lastCases with
    | cast j => simp [complete,advance,stepVec,v]
    | last =>
      rw [Fin.sum_univ_castSucc] at hw
      simp only [complete,advance,stepVec,Fin.snoc_last,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,v,sum_add_distrib,← mul_sum]
      linear_combination -((i:ℝ)*margin) * hw
  rw [hh,hw1,mul_one]

def side (t : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  if t = ∅ then 2 * (∑ i, x i) < 1+1/9
  else t ≠ univ ∧ LongInside t x 0

theorem open_side (t : Finset (Fin n)) : IsOpen {x | side t x} := by
  by_cases ht : t = ∅
  · simp only [side,ht,ite_true]
    exact isOpen_lt (by fun_prop) continuous_const
  by_cases hu : t = univ
  · simp only [side,ht,ite_false]; simp [hu]
  simp only [side,ht,hu,ite_false,ne_eq,not_false_eq_true,true_and]
  exact (isOpen_longInside t).preimage (show Continuous (fun x => (x,(0:ℝ))) by fun_prop)

theorem choose_side {x : Fin n → ℝ} (hx : x ∈ Shares.region n) :
    ∃ t, side t x := by
  obtain ⟨b,⟨δ,hδ,_,_,_,h⟩,hb⟩ := hx
  have hc : b.col.contains x := fun i => ⟨(hb i).1.le,(hb i).2.le⟩
  rcases h with h | ⟨t,ht,ht',h⟩
  · refine ⟨∅,?_⟩
    have hp : 2 * (∑ i, x i) + δ ≤ 1+1/9 := h x hc
    simp only [side,ite_true]
    linarith
  refine ⟨t,?_⟩
  unfold side
  split
  · next hh => exact (ht.ne_empty hh).elim
  refine ⟨ht',?_⟩
  have hlong : Shares.long δ t x := h x hc
  simp only [Shares.long] at hlong
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hlong
  simp only [LongInside]
  split_ands
  all_goals first | (intro i hi; linarith! [h₈ i hi]) | linarith!

/- The middle of three separated visits using the same split has
    a full margin. Each defining affine form has nonzero integer slope. -/
set_option maxHeartbeats 900000 in
theorem middle {t : Finset (Fin n)} {x y z : Fin n → ℝ} (hn : 1 ≤ n) (hu : n ≤ 4)
    (hx : side t x) (hy : y ∈ domain (1/9) n) (hz : side t z)
    {a b : ℝ} (ha : margin ≤ a) (hb : margin ≤ b)
    (he : ∀ l, x l = y l - a) (hf : ∀ l, z l = y l + b) :
    y ∈ region n := by
  have hpos (i : Fin n) : 0 < y i ∧ y i < 1 := by
    have h1 : 1/9 < y i := by simpa [complete] using hy.2 i.castSucc
    have h2 : y i < 1 - ∑ j, y j := by simpa [complete] using hy.1 (Fin.castSucc_lt_last i)
    constructor <;> linarith [Finset.sum_nonneg (s := univ) (fun j _ => (domain_bounds hy j).1)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := margin_pos
  have hna := le_mul_of_one_le_left (hp.le.trans ha) hn'
  have hnb := le_mul_of_one_le_left (hp.le.trans hb) hn'
  by_cases ht : t = ∅
  · apply mem_region_short hn (by omega) hpos
    simp only [side,ht,ite_true,hf,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
    linarith
  have ht' : (1:ℝ) ≤ t.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr ht))
  have htn : (t.card:ℝ) ≤ n := by exact_mod_cast (card_finset_fin_le t)
  have hav := le_mul_of_one_le_left (hp.le.trans ha) ht'
  have hbv := le_mul_of_one_le_left (hp.le.trans hb) ht'
  have hua := mul_le_mul_of_nonneg_right htn (hp.le.trans ha)
  have hub := mul_le_mul_of_nonneg_right htn (hp.le.trans hb)
  simp only [side,ht,ite_false] at hx hz
  apply mem_region_long hn (by omega) hpos (nonempty_iff_ne_empty.mpr ht) hx.1
  obtain ⟨x1,x2,x3,x4,x5,x6,x7,x8⟩ := hx.2
  obtain ⟨z1,z2,z3,z4,z5,z6,z7,z8⟩ := hz.2
  simp only [LongInside]
  simp only [he,hf,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    at x1 x4 x8 z2 z3 z5 z6 z7
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [x1,hna,ha]
  · linarith only [z2,hnb,hb]
  · linarith only [z3,hnb,hb,hub]
  · linarith only [x4,hna,ha,hua]
  · linarith only [z5,hbv,hb]
  · linarith only [z6,hnb,hb,hbv,hp]
  · linarith only [z7,hnb,hb,hbv,hp]
  · intro i hi
    linarith only [x8 i hi,hna,ha,hua,hp]

def face (e : Fin n ↪o Fin (d+1)) (t : Finset (Fin n)) :=
  {z | z ∈ domain rough d ∧ complete z ∘ e ∈ domain (1/9) n ∧
    side t (complete z ∘ e) ∧ complete z ∘ e ∉ region n}

theorem face_meas (e : Fin n ↪o Fin (d+1)) (t : Finset (Fin n)) :
    MeasurableSet (face e t) := by
  have hc : Continuous (fun z => complete z ∘ e) :=
    continuous_pi fun i => (continuous_apply (e i)).comp continuous_complete
  exact (measurableSet_domain _ _).inter
    ((((measurableSet_domain _ _).inter ((open_side t).measurableSet.inter
       (isOpen_region n).measurableSet.compl))).preimage hc.measurable)

theorem face_bound (e : Fin n ↪o Fin (d+1)) (t : Finset (Fin n))
    (hd : d ≤ 8) (hn : 1 ≤ n) (hu : n ≤ 4) (h : n < d+1) :
    volume.real (face e t) ≤ 500*margin*cubature d := by
  obtain ⟨v,hv,hvsum,hw⟩ := direction e hu h
  refine tube_bound hd (by omega) (face_meas e t) (fun _ h => h.1) hv hvsum ?_
  intro z i j k hij hjk hi hj hk
  refine hj.2.2.2 (middle hn hu hi.2.2.1 hj.2.1 hk.2.2.1 (step_gap hij) (step_gap hjk) ?_ ?_)
  all_goals intro l; simp only [Function.comp_apply,hw]; ring

theorem layer_bound (hd : d ≤ 8) (hd' : 0 < d) :
    volume.real (domain rough d \ domain (1/9) d) ≤ 500*margin*cubature d := by
  refine tube_bound hd hd' ((measurableSet_domain _ _).diff (measurableSet_domain _ _))
    Set.sdiff_subset (v := 1) (fun _ => by norm_num [Pi.one_apply]) (by simpa using (show (d:ℝ) ≤ 8 by exact_mod_cast hd)) ?_
  obtain _ | d := d
  · omega
  intro z i j k hij _ hi hj _
  apply hj.2
  apply mem_domain_iff.mpr
  refine ⟨hj.1.1,?_⟩
  have h := (mem_domain_iff.mp hi.1).2
  simp only [advance,stepVec,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at h ⊢
  unfold rough at h
  linarith [step_gap hij,margin_pos]

end
end AdjacentPair.Shares.Fixed
