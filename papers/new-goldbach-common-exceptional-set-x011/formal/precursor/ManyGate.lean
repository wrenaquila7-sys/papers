import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkLabels

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   Replace the zero correlation in BatchWalkBarrier and BatchWalkRoutes by a small mean edge weight. -/

namespace AdjacentPair.Walk
open Finset
open scoped Classical
noncomputable section
namespace Kernel
variable {α : Type*} (A : Kernel α) {P V : α → ℝ} {B C : ℝ}
theorem prime_test_pairs (hp : 0 ≤ P) (hc : 0 < C)
    (n k : ℕ) (hn : 0 < n) :
    A.E P - A.E (P * A.test P C n k) ≤ (k:ℝ) * (C / ((n:ℝ) + 1)) +
      ((n:ℝ)/C)*A.E (P * A.T P) := by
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
    _ ≤ A.E ((k:ℝ) • (P * A.T g) + ((n:ℝ)/C) • (P * A.T P)) := by
      apply A.mono
      intro x
      have hs : 0 ≤ A.T P x := A.preserve _ hp x
      have hq : 0 ≤ min C (A.T P x) / C := div_nonneg (le_min hc.le hs) hc.le
      have hq' : min C (A.T P x) / C ≤ 1 := (div_le_one hc).mpr (min_le_left _ _)
      have hpow : 1-g x ≤ ((n:ℝ)/C)*A.T P x := by
        refine (geom_defect hq hq' n).trans ?_
        rw [div_mul_eq_mul_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hc.le
      have hdef := geom_defect (hw.1 x) (hw.2 x) k
      have ht : 1 - g x * (1 - A.T g x)^k ≤ k * A.T g x + (n/C) * A.T P x := by
        have hq0 : (1 - A.T g x)^k ≤ 1 := (hw.compl.pow k).2 x
        have hg1 : g x ≤ 1 := hg.2 x
        change 1 - (1-A.T g x)^k ≤ k*A.T g x at hdef
        linarith [mul_nonneg (sub_nonneg.mpr hq0) (sub_nonneg.mpr hg1)]
      change P x - P x * (g x * (1 - A.T g x) ^ k) ≤
        (k:ℝ) * (P x * A.T g x) + ((n:ℝ)/C)*(P x*A.T P x)
      linarith only [mul_le_mul_of_nonneg_left ht (hp x)]
    _ ≤ _ := by
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hw' (by positivity)) le_rfl

theorem barrier_pairs (hp : 0 ≤ P) (hc : 0 < C)
    (n k : ℕ) (hn : 0 < n)
    {γ η ε : ℝ} (hγ : 0 ≤ γ)
    (he : 1 - ε ≤ A.E (A.T 1))
    (hP : 1 - ε ≤ A.E P)
    (hV : γ - ε ≤ A.E V)
    (ht : A.E (V * A.test P C n k) ≤ γ * A.E (A.test P C n k) + ε)
    (hd : A.E (fun x => |V x - P x|) ≤ 1 - η) :
    η ≤ (4 + γ) * ε + γ / ((k:ℝ) + 1) + 2 * k * (C / ((n:ℝ) + 1)) +
      2*((n:ℝ)/C)*A.E (P * A.T P) := by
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
  have hh := A.prime_test_pairs hp hc n k hn
  have ht' := mul_le_mul_of_nonneg_left (A.test_density hp hc n k) hγ
  unfold f at cmp
  rw [div_eq_mul_one_div γ]
  linarith only [he, hP, hV, ht, hd, hh, ht', cmp,
    mul_le_mul_of_nonneg_left he hγ]

theorem pairs_obstruction {γ η : ℝ} (hB : 2 ≤ B) (hc : 0 < C) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
      ∀ (A : Kernel α) (ν V P : α → ℝ),
        0 ≤ ν → (∀ x, 1 ≤ 2 * ν x) → A.E ν ≤ 2 →
        A.Quadratic ν H δ → A.E (ν * (A.T ν - 1)^2) ≤ δ →
        Dom ν (V - fun _ => γ) B →
        A.LongTest (V - fun _ => γ) (2^j) d H δ →
        0 ≤ P → Dom ν P C → A.E (P * A.T P) ≤ c →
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
  let c := (η/4)/(2*((n:ℝ)/C))
  refine ⟨c,by unfold c; positivity,n+k,fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,h⟩ := single_test (α := α) n k j hB he
  refine ⟨H,min δ ε,hH,lt_min hδ he,?_⟩
  intro A ν V P hν hν' hν'' hq hflat hv ht hp hdom hmiss hunit hP hV hd
  have hδ' := min_le_left δ ε
  have hε' := min_le_right δ ε
  have ht' := h A ν (V - fun _ => γ) P C hν hν' hν'' hv
    (hq.weaken hν le_rfl hδ') (ht.weaken le_rfl hδ') hc hp hdom (hflat.trans hδ')
  rw [sub_mul, map_sub, show (fun _ : α => γ) * A.test P C n k =
      γ • A.test P C n k by ext; rfl, map_smul, smul_eq_mul] at ht'
  have hh := A.barrier_pairs (V := V) (η := η) (ε := ε) hp hc n k hn0 hγ.le
    (by linarith only [hunit,hε']) (by linarith only [hP,hε'])
    (by linarith only [hV,hε']) (by linarith only [(abs_le.mp ht').2]) hd
  have hε : (4 + γ) * ε = η / 4 := by unfold ε; field_simp
  have hsmall : 2*((n:ℝ)/C)*A.E (P * A.T P) ≤ η/4 :=
    (le_div_iff₀' (by positivity : 0 < 2*((n:ℝ)/C))).mp hmiss
  linarith only [hh,hε,hn',hk',hη,hsmall]

end Kernel
namespace Reflect
theorem pairs_gate {C γ η : ℝ} (hc : 2 ≤ C) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
      ∀ {I U : Finset ℤ} (hi : I.Nonempty) (hu : U.Nonempty)
      {i : ℕ} {h R W : ℤ} {ε b L M K A B : ℝ} {ν V P : ℤ → ℝ},
      h ∈ U → (∀ a ∈ U, a ≠ 0) →
      (∀ a ∈ U, ∀ d ∈ U, |a-d| ≤ R ∧ W ∣ a-d) →
      (∀ x, (Family.level hu i).law.w x ≤ A) →
      (∀ x, (Family.level hu j).law.w x ≤ B) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ b → 0 < K → 0 ≤ L →
      Thin I h (2^(i+1)*R) W b → Thin I h (2^(j+1)*R) W b →
      Sieve I h R W i M ε ν → Data I h R W j C η γ ε K L ν V P →
      (kernel hi hu).E (P * (kernel hi hu).T P) ≤ c →
      Bill hu i j n H δ ε b L M K A B → False := by
  obtain ⟨c,hc0,n,hn⟩ := Kernel.pairs_obstruction (α := ℤ) hc (by linarith : 0 < C) hγ hη
  refine ⟨c,hc0,n,fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,h⟩ := hn j
  refine ⟨H,δ,hH,hδ,?_⟩
  intro I U hi hu i a R W ε b L M K A B ν V P ha hz hl hA hB he he' hb hK hL
    hi' hj' hs hd hmiss ht
  have hr : 0 ≤ R := (abs_nonneg _).trans (hl a ha a ha).1
  have hr' : 0 ≤ 2^(i+1)*R := by positivity
  have h1 := mean_bound hs.joint (by have := degree_ge i;omega) hr'
  have h2 := quad_moments hi hu hz ha hl hH hδ i hA hs.bound hs.lower hs.cap he he' hb
    hs.joint hi' ht.pair
  have h3 := (flat hi hu hz hr' (label_shift hu ha hl i) hs.bound hs.cap
    hs.joint (degree_ge i) he hi').trans ht.flat
  have h4 : |av I (V - fun _ => γ)| ≤ δ := by
    rw [map_sub,av_const hi]
    exact hd.meanV.trans ht.small
  have h5 := long hi hu ha hl j hB hH.le he hK hL hd.size hj' hb hd.uni h4 ht.long
  have h6 := mass hi hu (label_shift hu ha hl i) hi'
  refine h (kernel hi hu) ν V P
    (fun x => (hs.bound x).1) hs.lower ?_ h2 h3 hd.col h5 hd.positive hd.prime
    hmiss ?_ ?_ ?_ ?_
  · change av I ν ≤ 2
    linarith only [he',(abs_le.mp h1).2]
  · exact (sub_le_sub_left ht.fringe _).trans h6
  · rw [avg_apply]
    linarith only [ht.small,(abs_le.mp hd.meanP).1]
  · rw [avg_apply]
    linarith only [ht.small,(abs_le.mp hd.meanV).1]
  · rw [avg_apply]
    exact hd.error

end Reflect
end
end AdjacentPair.Walk
#print axioms AdjacentPair.Walk.Reflect.pairs_gate
