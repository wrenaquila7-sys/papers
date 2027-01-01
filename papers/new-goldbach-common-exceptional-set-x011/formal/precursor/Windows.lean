import ManyGate

/- From small representation counts to small mean edge weight. Use the
   greatest label for the reflection, so no two right-hand points can
   contribute to any label. -/
namespace AdjacentPair.Walk
open Finset Reflect
open scoped Classical
noncomputable section

def repsIn (W : ℕ) (m a l u : ℤ) :=
  (grid W a l u).filter fun x => x.toNat.Prime ∧ (m-x).toNat.Prime
def scaleP (X W : ℕ) : ℝ := (W.totient:ℝ) / W * Real.log X
def few (X W : ℕ) (c : ℝ) (m a l u : ℤ) : Prop :=
  Window X W m a l u ∧
    ((repsIn W m a l u).card:ℝ) * scaleP X W ^ 2 * (20*W) ≤ c * X

variable {X W : ℕ} {h m a l u : ℤ} {I U : Finset ℤ} {c : ℝ}

def edgePoints (X W : ℕ) (I : Finset ℤ) (m : ℤ) :=
  let P := restrict X (primeCol X W)
  I.filter fun x => m-x ∈ I ∧ P x ≠ 0 ∧ P (m-x) ≠ 0

theorem edge_count (wh : Window X W h a l u) (_wm : Window X W m a l u) (hm : m ≤ h) :
    (edgePoints X W (domain W h a l u) m).card ≤ 2*(repsIn W m a l u).card := by
  let T := repsIn W m a l u
  let f := fun x => m-x
  have sub : edgePoints X W (domain W h a l u) m ⊆ T ∪ T.image f := by
    intro x hx
    obtain ⟨hx,hy,hx',hy'⟩ := mem_filter.mp hx
    have px := (restrict_prime hx').2
    have py := (restrict_prime hy').2
    by_cases hxL : x ∈ grid W a l u
    · exact mem_union_left _ (mem_filter.mpr ⟨hxL,px,py⟩)
    by_cases hyL : m-x ∈ grid W a l u
    · refine mem_union_right _ (mem_image.mpr ⟨m-x,mem_filter.mpr ⟨hyL,py,?_⟩,?_⟩)
      · rwa [sub_sub_cancel]
      · exact sub_sub_cancel _ _
    have hxR := (mem_Icc.mp (mem_filter.mp ((mem_union.mp hx).resolve_left hxL)).1).1
    have hyR := (mem_Icc.mp (mem_filter.mp ((mem_union.mp hy).resolve_left hyL)).1).1
    have := wh.gap
    omega
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem prime_value {x : ℤ} (hp : restrict X (primeCol X W) x ≠ 0) :
    restrict X (primeCol X W) x = scaleP X W := by
  unfold restrict primeCol scaleP at *
  split_ifs at * <;> simp_all

theorem paid (hw : 0 < W) (hw' : 10*W ≤ X) (hc : 0 < c)
    (wh : Window X W h a l u) (hm : m ≤ h) (hf : few X W c m a l u) :
    let I := domain W h a l u
    let P := restrict X (primeCol X W)
    av I (fun x => P x * (cut I (m-x)*P (m-x))) ≤ c := by
  intro I P
  have he : ∑ x ∈ I, P x * (cut I (m-x)*P (m-x)) =
      ∑ _ ∈ edgePoints X W I m, scaleP X W ^ 2 := by
    simp only [edgePoints,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : m-x ∈ I
    swap
    · simp [cut,h]
    by_cases h' : P x = 0
    · simp [P] at h'
      simp [P,h']
    by_cases h'' : P (m-x) = 0
    · simp [P] at h''
      simp [P,h'']
    change P x * _ = if m-x ∈ I ∧ P x ≠ 0 ∧ P (m-x) ≠ 0 then _ else _
    rw [ite_eq_left (show m-x ∈ I ∧ P x ≠ 0 ∧ P (m-x) ≠ 0 from ⟨h,h',h''⟩)]
    have h1 : P x = scaleP X W := prime_value h'
    have h2 : P (m-x) = scaleP X W := prime_value h''
    simp [cut,h,h1,h2,sq]
  have hp : 0 < I.card := (wh.ne hw hw').card_pos
  have hw0 : 0 < 10*(W:ℝ) := by positivity
  have hI : (X:ℝ) ≤ 10*W*I.card := (grid_card hw hw' wh.left).2.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card subset_union_left)) hw0.le)
  rw [av_apply,he,sum_const,nsmul_eq_mul,div_le_iff₀ (by positivity)]
  have hE : ((edgePoints X W I m).card:ℝ) ≤ 2*(repsIn W m a l u).card := by
    exact_mod_cast edge_count wh hf.1 hm
  refine (mul_le_mul_of_nonneg_right hE (sq_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ hw0
  linarith only [hf.2,mul_le_mul_of_nonneg_left hI hc.le]

theorem mean_paid (hw : 0 < W) (hw' : 10*W ≤ X) (hc : 0 < c)
    (wh : Window X W h a l u) (hu : U.Nonempty) (hm : ∀ m ∈ U, m ≤ h)
    (hf : ∀ m ∈ U, few X W c m a l u) :
    let P := restrict X (primeCol X W)
    let A := Reflect.kernel (wh.ne hw hw') hu
    A.E (P * A.T P) ≤ c := by
  intro P A
  let I := domain W h a l u
  change av I (fun x => P x * av U (fun m => cut I (m-x)*P (m-x))) ≤ c
  simp_rw [← av_mul]
  rw [av_comm]
  exact (av_mono (fun m h => paid hw hw' hc wh (hm m h) (hf m h))).trans_eq (av_const hu c)

end
end AdjacentPair.Walk
