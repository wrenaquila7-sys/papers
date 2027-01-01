import Structure
namespace NinthRoot
open Finset Filter
open scoped Classical Pointwise
open AdjacentPair AdjacentPair.Shares.Fixed
noncomputable section
variable {A U : Finset ℤ} {k : ℕ}

def totalSum (f : Fin k → A) : ℤ := ∑ i, (f i).val
def higherEnergy (A : Finset ℤ) (k : ℕ) : ℕ :=
  (univ.filter fun p : (Fin k → A) × (Fin k → A) => totalSum p.1 = totalSum p.2).card

theorem higherEnergy_mono (h : U ⊆ A) (k : ℕ) :
    higherEnergy U k ≤ higherEnergy A k := by
  let e (f : Fin k → U) : Fin k → A := fun i => ⟨f i,h (f i).property⟩
  have he : Function.Injective e := by
    intro f g hh
    funext i
    exact Subtype.ext (congrArg (fun a : A => a.val) (congrFun hh i))
  apply card_le_card_of_injOn (fun p => (e p.1,e p.2))
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ heq =>
      Prod.ext (he (congrArg Prod.fst heq)) (he (congrArg Prod.snd heq))

theorem totalSum_mem (f : Fin k → A) : totalSum f ∈ k • A := by
  have h (s : Finset (Fin k)) : ∑ i ∈ s, (f i).val ∈ s.card • A := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,sum_insert hi,add_nsmul,one_smul,add_comm]
      exact Finset.add_mem_add (f i).property ih
  simpa [totalSum] using h univ

theorem collisions (A : Finset ℤ) (k : ℕ) :
    A.card^(2*k) ≤ (k • A).card * higherEnergy A k := by
  let S : Finset (Fin k → A) := univ
  let T := k • A
  let F (b : ℤ) := S.filter fun f => totalSum f = b
  have hc : S.card = ∑ b ∈ T, (F b).card :=
    card_eq_sum_card_fiberwise (f := totalSum) (s := S) (t := T)
      (fun f _ => totalSum_mem f)
  let P := univ.filter fun p : (Fin k → A) × (Fin k → A) => totalSum p.1 = totalSum p.2
  have he : higherEnergy A k = ∑ b ∈ T, (F b).card^2 := by
    change P.card = _
    rw [card_eq_sum_card_fiberwise (s := P) (t := T)
      (f := fun p => totalSum p.1) (fun p _ => totalSum_mem p.1)]
    refine sum_congr rfl fun b _ => ?_
    have hf : (P.filter fun p => totalSum p.1 = b) = (F b) ×ˢ (F b) := by
      ext p
      simp only [P,F,S,mem_filter,mem_univ,true_and,mem_product]
      exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩
    rw [hf,card_product,sq]
  have h : S.card = A.card ^ k := by simp [S]
  rw [Nat.mul_comm 2,pow_mul,← h,hc,he]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
    sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) (fun b => (F b).card)

def EnergyBound (t : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℤ, failures X A →
    (A.card:ℝ)^(2*k) ≤ (X:ℝ)^t * higherEnergy A k

theorem energy (h : PrimitiveDirichletLZerosOnLine) {t : ℝ} (ht : rough < t) (k : ℕ) :
    EnergyBound t k := by
  obtain ⟨u,hu,hu'⟩ := _root_.exists_between ht
  let ε := (t-u)/((2*k:ℕ)+1:ℝ)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  filter_upwards [structured h hu hε k,eventually_ge_atTop 1] with X hs hx A hh
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by positivity
  have hp : ((X:ℝ)^ε)^(2*k)*(X:ℝ)^u ≤ (X:ℝ)^t := by
    rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    have he : ε * ((2*k:ℕ)+1:ℝ) = t-u := div_mul_cancel₀ _ (by positivity)
    linarith
  by_cases ha : A.Nonempty
  · obtain ⟨U,hsu,hn,hsize,hsum⟩ := hs A ha hh
    have he := (collisions U k).trans (Nat.mul_le_mul
      (card_le_card_sub_right (hn.nsmul (n := k))) (higherEnergy_mono hsu k))
    have he' : (U.card:ℝ)^(2*k) ≤ ((k • U - k • U).card:ℝ) * higherEnergy A k := by
      exact_mod_cast he
    calc
      _ ≤ ((X:ℝ)^ε * U.card)^(2*k) := pow_le_pow_left₀ (by positivity) hsize _
      _ ≤ ((X:ℝ)^ε)^(2*k)*((X:ℝ)^u * higherEnergy A k) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (he'.trans
          (mul_le_mul_of_nonneg_right hsum (by positivity))) (by positivity)
      _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hp (by positivity)
  rw [not_nonempty_iff_eq_empty.mp ha]
  by_cases hz : k = 0
  · subst k
    have he : higherEnergy ∅ 0 = 1 := by
      simp [higherEnergy,totalSum]
    rw [he]
    simpa using Real.one_le_rpow hx' (rough_pos.trans ht).le
  rw [card_empty,Nat.cast_zero,zero_pow (by omega : 2*k ≠ 0)]
  positivity

end
end NinthRoot
#print axioms NinthRoot.energy
namespace NinthRoot
open Finset Filter AdjacentPair AdjacentPair.Shares.Fixed
open scoped Classical
noncomputable section

/-- Pull an equal-sum tuple back through the affine map, with no loss in energy. -/
theorem pull_energy {a q : ℤ} (hq : q ≠ 0) (D : Finset ℤ) (k : ℕ) :
    higherEnergy (D.image (fun i => a+q*i)) k ≤ higherEnergy D k := by
  let f (i : ℤ) := a+q*i
  let A := D.image f
  have h (x : A) : ∃ i : D, f i.val = x.val := by
    obtain ⟨i,hi,he⟩ := mem_image.mp x.property
    exact ⟨⟨i,hi⟩,he⟩
  choose g hg using h
  let F (x : Fin k → A) := fun i => g (x i)
  have hi : Function.Injective F := by
    intro u v he
    funext i
    apply Subtype.ext
    have h' : g (u i) = g (v i) := congrFun he i
    exact (hg _).symm.trans ((congrArg (fun z : D => f z.val) h').trans (hg _))
  have ht (x : Fin k → A) : totalSum x = k*a + q*totalSum (F x) := by
    unfold totalSum
    conv_lhs => arg 2; ext i; rw [← hg (x i)]
    simp [f,F,sum_add_distrib,mul_sum]
  apply card_le_card_of_injOn (fun p => (F p.1,F p.2))
  · intro p hp
    obtain ⟨_,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ht,ht] at he
    exact mul_left_cancel₀ hq (add_left_cancel he)
  · exact fun _ _ _ _ heq =>
      Prod.ext (hi (congrArg Prod.fst heq)) (hi (congrArg Prod.snd heq))

def InProgression (X : ℕ) (a q : ℤ) (D : Finset ℤ) :=
  ∀ i ∈ D, (X:ℤ) ≤ a+q*i ∧ a+q*i < 2*X ∧ Even (a+q*i) ∧ bad (a+q*i).toNat

def ProgressionBound (t : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a q : ℤ, q ≠ 0 → ∀ D : Finset ℤ, InProgression X a q D →
    (D.card:ℝ)^(2*k) ≤ (X:ℝ)^t * higherEnergy D k ∧
    ∀ L : ℝ, 0 ≤ L → higherEnergy D k ≤ L * (D.card:ℝ)^k → (D.card:ℝ)^k ≤ L*(X:ℝ)^t

theorem progression (h : PrimitiveDirichletLZerosOnLine) {t : ℝ} (ht : rough < t) (k : ℕ) :
    ProgressionBound t k := by
  filter_upwards [energy h ht k] with X hX a q hq D hD
  have hf : Function.Injective (fun i : ℤ => a+q*i) :=
    fun _ _ he => mul_left_cancel₀ hq (add_left_cancel he)
  have ha : failures X (D.image (fun i => a+q*i)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hD _ hi
  have hu := (hX _ ha).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (pull_energy (a := a) hq D k)) (by positivity))
  rw [card_image_of_injective D hf] at hu
  refine ⟨hu,?_⟩
  intro L hL hE
  by_cases hp : 0 < (D.card:ℝ)^k
  · have hev := hu.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    rw [two_mul,pow_add,← mul_assoc,mul_comm _ L] at hev
    exact le_of_mul_le_mul_right hev hp
  exact (not_lt.mp hp).trans (by positivity)
end
end NinthRoot
#print axioms NinthRoot.progression
