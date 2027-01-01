import Statements
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin.Goldbach.DoubleSieveBoxPrime
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger.Goldbach.TwistedMangoldtContour

/- Standalone implication at CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3.
   The elementary noncoprime lemma is from Taskd7633dd858178f9bdbc49612.lean,
   lines 10757–10788. The rest is adapted from TwistedMangoldtReal and
   FrontierTwistedMangoldtPrefix. Changes use primitive GRH as a parameter,
   isolate the cut lemma, rename declarations and remove unused imports.
   Apache-2.0. Copyright 2026 the Goldbach Frontier authors and contributors. -/

namespace NinthRoot
open Finset FrontierTwist

set_option maxHeartbeats 4000000 in
theorem vonMangoldt_noncoprime_le (q M : ℕ) (hq : 0 < q) :
    ∑ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q), ArithmeticFunction.vonMangoldt m ≤
      (Nat.log 2 M : ℝ) * Real.log q := by
  classical
  have hsub : ∀ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q),
      ArithmeticFunction.vonMangoldt m ≠ 0 → m ∈ (q ^ Nat.log 2 M).divisors := by
    intro m hm hΛ
    obtain ⟨hmem, hncop⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hM⟩ := Finset.mem_Icc.mp hmem
    obtain ⟨p, k, hp, _, rfl⟩ :=
      (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hpq : p ∣ q := by
      by_contra hpq
      exact hncop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq))
    have hkL : k ≤ Nat.log 2 M :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hM)
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkL), (pow_pos hq _).ne'⟩
  calc ∑ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q), ArithmeticFunction.vonMangoldt m
      = ∑ m ∈ ((Icc 1 M).filter (fun m => ¬ m.Coprime q)).filter
          (fun m => ArithmeticFunction.vonMangoldt m ≠ 0),
          ArithmeticFunction.vonMangoldt m := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ (q ^ Nat.log 2 M).divisors, ArithmeticFunction.vonMangoldt m :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
            exact hsub m h1 h2)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q ^ Nat.log 2 M : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 M : ℝ) * Real.log q := by
        rw [Nat.cast_pow, Real.log_pow]

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.TwistedMangoldtReal (v0.2.0).
Adapted for Goldbach Proofs.
-/

open Finset ArithmeticFunction Complex
open scoped Interval

namespace RealPrefix

noncomputable def tw {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

theorem two_le_bigLog {N : ℕ} [NeZero N] {τ u : ℝ} (hu : 2 ≤ u) :
    2 ≤ Real.log (2 * N * u * (|τ| + 2)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hτ0 := abs_nonneg τ
  have hbig : (8 : ℝ) ≤ 2 * N * u * (|τ| + 2) := by
    have h1 : (2 : ℝ) ≤ N * u := by nlinarith
    nlinarith
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  have h2 := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hbig
  linarith

theorem four_mul_le_big {N : ℕ} [NeZero N] (τ : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    4 * u ≤ 2 * N * u * (|τ| + 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hτ0 := abs_nonneg τ
  have h1 : (2 : ℝ) ≤ N * (|τ| + 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * u)]

theorem tw_sub_primitive_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, tw χ τ n - ∑ n ∈ Icc 1 M, tw χ.primitiveCharacter τ n‖ ≤
      Nat.log 2 M * Real.log q := by
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun n => ¬ n.Coprime q)]
  rw [Finset.sum_eq_zero (s := (Icc 1 M).filter (fun n => ¬¬ n.Coprime q)) ?_, add_zero]
  · calc _ ≤ ∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q),
          ‖tw χ τ n - tw χ.primitiveCharacter τ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q), Λ n := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter] at hn
          have hχ0 : χ (n : ZMod q) = 0 := by
            apply MulChar.map_nonunit
            rw [ZMod.isUnit_iff_coprime]
            exact hn.2
          have hn0 : 0 < n := (Finset.mem_Icc.mp hn.1).1
          have hre : (-(τ : ℂ) * Complex.I).re = 0 := by simp
          rw [tw, tw, hχ0, mul_zero, zero_mul, zero_sub, norm_neg, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn0), hre, Real.rpow_zero, mul_one]
          calc Λ n * ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ Λ n * 1 :=
                mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
                  ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ n := mul_one _
      _ ≤ _ := vonMangoldt_noncoprime_le q M (NeZero.pos q)
  · intro n hn
    rw [Finset.mem_filter, not_not] at hn
    have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.2 hn.2)
    push_cast at h
    rw [tw, tw, h, sub_self]

theorem primitiveCharacter_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem natLog_mul_log_le {q : ℕ} [NeZero q] (τ : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log q ≤ 2 * Real.log (2 * q * u * (|τ| + 2)) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hτ0 := abs_nonneg τ
  have hu0 : (0 : ℝ) < u := by linarith
  have hn2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hn0 : (0 : ℝ) < ⌊u⌋₊ := by exact_mod_cast (show 0 < ⌊u⌋₊ by omega)
  have hk : (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log 2 ≤ Real.log u := by
    have h := Nat.pow_log_le_self 2 (by omega : ⌊u⌋₊ ≠ 0)
    have h' : ((2 : ℝ) ^ Nat.log 2 ⌊u⌋₊) ≤ ⌊u⌋₊ := by exact_mod_cast h
    have h3 := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at h3
    exact h3.trans (Real.log_le_log hn0 (Nat.floor_le hu0.le))
  have hbig := four_mul_le_big (N := q) τ hu
  have h4 : (4 : ℝ) ≤ u * (|τ| + 2) := by nlinarith
  have hqbig : (q : ℝ) ≤ 2 * q * u * (|τ| + 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 2 * q)]
  have hlu : Real.log u ≤ Real.log (2 * q * u * (|τ| + 2)) :=
    Real.log_le_log hu0 (by linarith)
  have hlq : Real.log q ≤ Real.log (2 * q * u * (|τ| + 2)) :=
    Real.log_le_log (by linarith) hqbig
  have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnl0 : (0 : ℝ) ≤ Nat.log 2 ⌊u⌋₊ := Nat.cast_nonneg _
  have h1 : (Nat.log 2 ⌊u⌋₊ : ℝ) ≤ 3 / 2 * Real.log u := by
    nlinarith [mul_nonneg hnl0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 2 / 3)]
  calc (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log q ≤ (3 / 2 * Real.log u) * Real.log q :=
        mul_le_mul_of_nonneg_right h1 hlq0
    _ ≤ (3 / 2 * Real.log (2 * q * u * (|τ| + 2))) * Real.log (2 * q * u * (|τ| + 2)) :=
        mul_le_mul (by linarith) hlq hlq0 (by linarith)
    _ ≤ 2 * Real.log (2 * q * u * (|τ| + 2)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (2 * q * u * (|τ| + 2)))]

theorem final_combine {S S' m : ℂ} {K s L L' e : ℝ} (h1 : ‖S' - m‖ ≤ K * s * L' ^ 2)
    (h2 : ‖S - S'‖ ≤ e) (he : e ≤ 2 * L ^ 2) (hs : 1 ≤ s) (hK : 0 < K) (hL' : 0 ≤ L')
    (hLL : L' ≤ L) : ‖S - m‖ ≤ (K + 2) * s * L ^ 2 := by
  have e1 : S - m = (S - S') + (S' - m) := by ring
  have t := norm_add_le (S - S') (S' - m)
  rw [← e1] at t
  have hsq : L' ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hL' hLL 2
  have h3 : K * s * L' ^ 2 ≤ K * s * L ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hK.le (by linarith))
  have h4 : 2 * L ^ 2 ≤ 2 * s * L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg L)]
  have h5 : (K + 2) * s * L ^ 2 = K * s * L ^ 2 + 2 * s * L ^ 2 := by ring
  linarith

private theorem phaseSum_eq (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * phase t n) =
    ∑ n ∈ Icc 1 N, tw χ t n := by
  classical
  rw [show Finset.range (N+1) = insert 0 (Icc 1 N) by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega, sum_insert (by simp)]
  rw [show χ (↑(0 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt 0 : ℂ) * phase t 0 = 0 by simp,
    zero_add]
  apply sum_congr rfl
  intro n hn
  rw [tw, phase_eq_cpow t (Finset.mem_Icc.mp hn).1, neg_mul, mul_comm (χ _)]

theorem real_primitive (hGRH : PrimitiveDirichletLZerosOnLine) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (t u : ℝ) (hu : 2 ≤ u) :
    ‖(∑ n ∈ Icc 1 ⌊u⌋₊, tw χ t n) -
      (if χ = 1 then (u : ℂ) ^ (1 - t * I) / (1 - t * I) else 0)‖ ≤
    (72 * primTwistedConst + 1) * Real.sqrt u *
      Real.log (2 * q * u * (|t| + 2)) ^ 2 := by
  classical
  let N := ⌊u⌋₊
  have hNu : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have huN : u ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one u).le
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hu)
  have hN1 : 1 ≤ N := by omega
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  let Q : ℝ := 2 * q * u * (|t| + 2)
  have hQbase : 4 * u ≤ Q := four_mul_le_big t hu
  have hQ8 : 8 ≤ Q := by linarith
  have hqQ : (q : ℝ) ≤ Q := by
    have hp := mul_le_mul (show (2 : ℝ) ≤ 2 * u by linarith)
      (show (2 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t]) (by norm_num) (by positivity)
    have ha : 1 ≤ 2 * u * (|t| + 2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (q : ℝ) by positivity)]
  have htQ : 2 * |t| ≤ Q := by
    have hqu : 1 ≤ (q : ℝ) * u :=
      (show (1 : ℝ) ≤ u by linarith).trans (le_mul_of_one_le_left (by linarith) hq)
    nlinarith [mul_le_mul_of_nonneg_right hqu (show 0 ≤ 2 * (|t| + 2) by positivity)]
  have hNsQ : (N : ℝ) + 2 ≤ Q := by linarith
  have hQpow : Q ≤ Q ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ Q by linarith) 2
    have h1 : (1 : ℝ) ≤ Q ^ 2 := by simpa only [one_pow] using h
    calc
      Q = Q * 1 := (mul_one _).symm
      _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Q ^ 3 := by ring
  let A : ℝ := 4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)
  have hApos : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ N + 2 by linarith) 3
    have habs := abs_nonneg t
    have hp : (1 : ℝ) ≤ 2 * |t| + ((N : ℝ) + 2) ^ 3 + 4 := by norm_num at hpow; linarith
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (4 : ℝ) * q by positivity)]
  have hAQ : A ≤ Q ^ 6 := by
    have hc : ((N : ℝ) + 2) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (by positivity) hNsQ 3
    have hinner : 2 * |t| + ((N : ℝ) + 2) ^ 3 + 4 ≤ 3 * Q ^ 3 := by linarith
    calc
      A ≤ (4 * Q) * (3 * Q ^ 3) := mul_le_mul (by linarith) hinner (by positivity) (by linarith)
      _ = 12 * Q ^ 4 := by ring
      _ ≤ Q ^ 2 * Q ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (Q - 8)]
      _ = Q ^ 6 := by ring
  have hL : 2 ≤ Real.log Q := two_le_bigLog (N := q) hu
  have hlogA : Real.log A ≤ 6 * Real.log Q := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hApos hAQ
  have hlogSq := pow_le_pow_left₀ (Real.log_nonneg hA1) hlogA 2
  have hsqrt : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt u := by
    have ht := Real.sqrt_le_sqrt (show (N : ℝ) + 1 ≤ 4 * u by linarith)
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at ht
  have hmain :
      ‖(if χ = 1 then (N : ℂ) ^ (1 - t * I) / (1 - t * I) else 0) -
        (if χ = 1 then (u : ℂ) ^ (1 - t * I) / (1 - t * I) else 0)‖ ≤ 1 := by
    by_cases h : χ = 1
    · simpa only [h, if_true, norm_sub_rev] using integral_power_close t u hN1 hNu huN
    · simp [h]
  have hi := primitive_twisted_vonMangoldt_bound χ hprim hN1 t (hGRH q χ hprim)
  rw [phaseSum_eq] at hi
  have hi' : ‖(∑ n ∈ Icc 1 N, tw χ t n) -
      (if χ = 1 then (N : ℂ) ^ (1 - t * I) / (1 - t * I) else 0)‖ ≤
      primTwistedConst * Real.sqrt ((N : ℝ) + 1) * Real.log A ^ 2 := by
    simpa only [A, add_assoc, show (2 : ℝ) + 2 = 4 by norm_num] using hi
  have hsq : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  have hbudget : 1 ≤ Real.sqrt u * Real.log Q ^ 2 := by
    have hL2 : 1 ≤ Real.log Q ^ 2 := by nlinarith
    exact (one_mul (1 : ℝ)).symm.le.trans
      (mul_le_mul hsq hL2 (by norm_num) (by positivity))
  let S : ℂ := ∑ n ∈ Icc 1 N, tw χ t n
  let m₀ : ℂ := if χ = 1 then (N : ℂ) ^ (1 - t * I) / (1 - t * I) else 0
  let m : ℂ := if χ = 1 then (u : ℂ) ^ (1 - t * I) / (1 - t * I) else 0
  change ‖S - m‖ ≤ _
  calc
    ‖S - m‖ ≤ ‖S - m₀‖ + ‖m₀ - m‖ := by
      rw [show S - m = (S - m₀) + (m₀ - m) by ring]
      exact norm_add_le _ _
    _ ≤ primTwistedConst * Real.sqrt ((N : ℝ) + 1) * Real.log A ^ 2 + 1 := add_le_add hi' hmain
    _ ≤ primTwistedConst * (2 * Real.sqrt u) * (6 * Real.log Q) ^ 2 +
        Real.sqrt u * Real.log Q ^ 2 := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt primTwistedConst_pos.le)
          hlogSq (sq_nonneg _) (mul_nonneg primTwistedConst_pos.le (by positivity))) hbudget
    _ = _ := by change _ = (72 * primTwistedConst + 1) * Real.sqrt u * Real.log Q ^ 2; ring

end RealPrefix

open RealPrefix

theorem prefix_of_grh (hGRH : PrimitiveDirichletLZerosOnLine) :
    (∃ K : ℝ, 0 < K ∧ Goldbach.DSBox.TwistBound K) := by
  let K : ℝ := 72 * primTwistedConst + 1
  have hK : 0 < K := by dsimp [K]; linarith only [primTwistedConst_pos]
  refine ⟨K + 2, by linarith only [hK], ?_⟩
  unfold Goldbach.DSBox.TwistBound
  intro q _ χ τ u hu
  have hcond : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc₀ : (0 : ℝ) < χ.conductor := Nat.cast_pos.mpr (NeZero.pos χ.conductor)
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hu₀ : 0 < u := by linarith only [hu]
  have hτ₀ : 0 < |τ| + 2 := by linarith only [abs_nonneg τ]
  have hL'₀ : 0 ≤ Real.log (2 * χ.conductor * u * (|τ| + 2)) :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_bigLog (N := χ.conductor) (τ := τ) hu)
  have hLL : Real.log (2 * χ.conductor * u * (|τ| + 2)) ≤
      Real.log (2 * q * u * (|τ| + 2)) := by
    apply Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num) hc₀) hu₀) hτ₀)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcq (by norm_num)) hu₀.le) hτ₀.le
  have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith only [hu])
  have h' := real_primitive hGRH χ.primitiveCharacter χ.primitiveCharacter_isPrimitive τ u hu
  have herr := tw_sub_primitive_le χ τ ⌊u⌋₊
  have he := natLog_mul_log_le (q := q) τ hu
  have hone := primitiveCharacter_eq_one_iff χ
  have hbound : ‖(∑ n ∈ Icc 1 ⌊u⌋₊, tw χ τ n) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
      (K + 2) * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2 := by
    by_cases hp : χ = 1
    · rw [if_pos hp]
      rw [if_pos (hone.mpr hp)] at h'
      exact final_combine (K := K) h' herr he hs hK hL'₀ hLL
    · rw [if_neg hp]
      rw [if_neg (fun h => hp (hone.mp h))] at h'
      exact final_combine (K := K) h' herr he hs hK hL'₀ hLL
  simpa only [tw, neg_mul] using hbound

end NinthRoot
#print axioms NinthRoot.prefix_of_grh
