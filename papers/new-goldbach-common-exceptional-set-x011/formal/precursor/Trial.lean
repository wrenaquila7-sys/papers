import OrdinaryQuant

/- Adapted from CGandGameEngineLearner/goldbach-proofs
   14b0f710e77dc398e55ef3aeed80fc3851b47cf3 (Apache 2.0).
   SharesLimit and SharesRegion with fixed column margin and fixed roughness. -/

namespace AdjacentPair.Shares.Trial
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

def margin : ℝ := 5 / 10000
def rough : ℝ := 1 / 9 - margin / 2

def charge (f : Weight) : ℝ :=
  ∑ d ∈ Icc 1 8, ∫ z in domain rough d, |f (d+1) (complete z)| / ∏ i, complete z i
/-- Approximation relative to every fixed bounded measurable background. -/
def Realizable (f : Weight) : Prop :=
  Bounded f ∧ ∀ g : Weight, Bounded g → charge (f + g) < 1 →
    ∃ (cs : List Column) (δ : ℝ), 0 < δ ∧ (∀ c ∈ cs, admitted (margin + δ) c) ∧
      charge (correction cs + g) < 1
theorem realizable_correction {cs : List Column} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ c ∈ cs, admitted (margin + δ) c) : Realizable (correction cs) :=
  ⟨bounded_correction _, fun _ _ h => ⟨cs,δ,hδ,hc,h⟩⟩

theorem realizable_zero : Realizable 0 := by
  rw [show (0 : Weight) = correction [] by funext k x; simp [correction, score_nil]]
  exact realizable_correction (δ := 1) zero_lt_one (by simp)

theorem Realizable.add {f g : Weight} (hf : Realizable f) (hg : Realizable g) :
    Realizable (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro v hv h
  rw [add_assoc] at h
  obtain ⟨cs, δ, hδ, hc, hc'⟩ := hf.2 (g+v) (hg.1.add hv) h
  rw [add_left_comm] at hc'
  obtain ⟨ds, ε, hε, hd, hd'⟩ := hg.2 (correction cs + v) ((bounded_correction _).add hv) hc'
  refine ⟨ds ++ cs, min ε δ, lt_min hε hδ, ?_, ?_⟩
  · intro c hmem
    rcases List.mem_append.mp hmem with h' | h'
    · exact admitted_mono (add_le_add le_rfl (min_le_left _ _)) (hd c h')
    · exact admitted_mono (add_le_add le_rfl (min_le_right _ _)) (hc c h')
  · rw [correction_append, add_assoc]
    exact hd'

theorem charge_tendsto {F : ℕ → Weight} {f : Weight}
    (hm : ∀ m, Bounded (F m))
    (hb : ∀ k, ∃ C : ℝ, ∀ m x, |F m k x| ≤ C)
    (ht : ∀ k x, Tendsto (fun m => F m k x) atTop (𝓝 (f k x))) :
    Tendsto (fun m => charge (F m)) atTop (𝓝 (charge f)) := by
  unfold charge
  refine tendsto_finsetSum _ fun d _ => ?_
  obtain ⟨C, hC⟩ := hb (d+1)
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hs : (0:ℝ) < rough := by norm_num [rough,margin]
  refine tendsto_integral_of_dominated_convergence (fun _ => C / rough^(d+1)) ?_
    (integrableOn_const (volume_domain_ne_top hs.le d)) ?_ ?_
  · intro m
    apply Measurable.aestronglyMeasurable
    refine (((hm m (d+1)).1.comp continuous_complete.measurable).abs.div ?_)
    exact Finset.measurable_fun_prod _ fun i _ =>
      ((continuous_apply i).comp continuous_complete).measurable
  · intro m
    filter_upwards [ae_restrict_mem (measurableSet_domain rough d)] with z hz
    have hp := pow_pos hs (d+1)
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (hp.trans_le (prod_lower hs hz))]
    exact div_le_div₀ hc (hC _ _) hp (prod_lower hs hz)
  · exact Eventually.of_forall fun z => (ht (d+1) (complete z)).abs.div_const _

theorem realizable_limit {F : ℕ → Weight} {f : Weight}
    (hf : ∀ m, Realizable (F m))
    (hb : ∀ k, ∃ C : ℝ, ∀ m x, |F m k x| ≤ C)
    (ht : ∀ k x, Tendsto (fun m => F m k x) atTop (𝓝 (f k x))) :
    Realizable f := by
  constructor
  · intro k
    obtain ⟨C,hC⟩ := hb k
    refine ⟨measurable_of_tendsto_metrizable (f := fun m => F m k)
      (fun m => ((hf m).1 k).1) (tendsto_pi_nhds.mpr (ht k)), C, ?_⟩
    exact fun x => le_of_tendsto (ht k x).abs (Eventually.of_forall fun m => hC m x)
  · intro g hg h
    have hlim : Tendsto (fun m => charge (F m + g)) atTop (𝓝 (charge (f+g))) := by
      refine charge_tendsto (fun m => (hf m).1.add hg) ?_ (fun k x => (ht k x).add_const _)
      intro k
      obtain ⟨C,hC⟩ := hb k
      obtain ⟨D,hD⟩ := (hg k).2
      exact ⟨C+D, fun m x => (abs_add_le _ _).trans (add_le_add (hC m x) (hD x))⟩
    obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds h)).exists
    exact (hf m).2 g hg hm
variable {n : ℕ}
/-- Any real multiple can be inserted before lifting to all possible marked positions. -/
def Local (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ a : ℝ, Realizable (lift (fun x => a * f x))

theorem Local.realize {f : (Fin n → ℝ) → ℝ} (h : Local f) :
    Realizable (lift f) := by simpa using h 1

theorem local_zero : Local (n := n) (fun _ => 0) := by
  intro a
  convert realizable_zero using 1
  funext k x
  simp [lift]

theorem local_box {c : Column} {δ : ℝ} (hp : 0 < δ) (hc : admitted (margin + δ) c) :
    Local ({x | c.contains x}.indicator (fun _ => (1:ℝ))) := by
  intro a
  let c' := {c with price := a}
  have hr := realizable_correction (cs := [c']) hp (by simp; exact hc)
  convert hr using 1
  funext k x
  by_cases h : c.n < k
  · simp only [lift, correction, score_cons, score_nil, add_sub_cancel_right, marks, c',
      h, ite_true, true_and, Set.indicator, Set.mem_ofPred_eq, Finset.mul_sum, Column.contains]
    refine sum_congr rfl fun t _ => ?_
    congr 2
  · simp [lift, correction, score, marks, c', h]

theorem Local.add {f g : (Fin n → ℝ) → ℝ} (hf : Local f) (hg : Local g) :
    Local (fun x => f x + g x) := by
  intro a
  convert (hf a).add (hg a) using 1
  funext k x
  by_cases h : n < k <;> simp [lift,h, mul_add, Finset.sum_add_distrib]

theorem Local.mul {f : (Fin n → ℝ) → ℝ} (hf : Local f) (a : ℝ) :
    Local (fun x => a * f x) := by
  intro b
  simpa only [mul_assoc] using hf (b*a)

theorem Local.sub {f g : (Fin n → ℝ) → ℝ} (hf : Local f) (hg : Local g) :
    Local (fun x => f x - g x) := by simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem local_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Local (f i)) : Local (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (local_zero (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem local_limit {F : ℕ → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ m, Local (F m)) {C : ℝ}
    (hb : ∀ m x, |F m x| ≤ C)
    (ht : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (f x))) : Local f := by
  intro a
  refine realizable_limit (fun m => hf m a) ?_ ?_
  · intro k
    have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
    refine ⟨∑ _t : Fin n ↪o Fin k, |a| * C, ?_⟩
    intro m x
    unfold lift
    split
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro t _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb m _) (abs_nonneg a)
    · rw [abs_zero]
      exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg a) hc
  · intro k x
    by_cases h : n < k
    · simp only [lift, h, ite_true]
      exact tendsto_finsetSum _ fun t _ => (ht (x ∘ t)).const_mul a
    · simpa only [lift, h, ite_false] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

abbrev Box (n : ℕ) := (Fin n → ℚ) × (Fin n → ℚ)

def Box.col (b : Box n) : Column := ⟨n,b.1,b.2,1⟩

def Box.good (b : Box n) : Prop := ∃ δ : ℝ, 0 < δ ∧ admitted (margin + δ) b.col

def Box.inside (b : Box n) : Set (Fin n → ℝ) :=
  {x | ∀ i, (b.1 i : ℝ) < x i ∧ x i < b.2 i}

def region (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ b : Box n, b.good ∧ x ∈ b.inside}

theorem Box.isOpen_inside (b : Box n) : IsOpen b.inside := by
  simp only [inside, Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

theorem isOpen_region (n : ℕ) : IsOpen (region n) := by
  simp only [region, Set.ofPred_exists]
  refine isOpen_iUnion fun b => ?_
  by_cases hb : b.good
  · simp only [hb,true_and]
    exact b.isOpen_inside
  · simp [hb]

theorem Box.good.subbox {b c : Box n} (hb : b.good)
    (h : ∀ i, b.1 i ≤ c.1 i ∧ c.1 i < c.2 i ∧ c.2 i ≤ b.2 i) : c.good := by
  obtain ⟨δ,hδ,h₁,h₅,hb,hshort⟩ := hb
  have hs : ∀ x : Fin n → ℝ, c.col.contains x → b.col.contains x := by
    intro x hx i
    exact ⟨le_trans (Rat.cast_le.mpr (h i).1) (hx i).1,
      le_trans (hx i).2 (Rat.cast_le.mpr (h i).2.2)⟩
  refine ⟨δ,hδ,h₁,h₅,fun i => ⟨(hb i).1.trans_le (h i).1, (h i).2.1,
    (h i).2.2.trans_lt (hb i).2.2⟩, ?_⟩
  rcases hshort with hh | ⟨t, ht, ht', hh⟩
  · exact .inl fun x hx => hh x (hs x hx)
  · exact .inr ⟨t,ht,ht',fun x hx => hh x (hs x hx)⟩

def test (s : Set (Fin n → ℝ)) := s.indicator (fun _ => (1:ℝ))

theorem local_test_empty : Local (test (n := n) ∅) := by simpa [test] using (local_zero (n := n))

theorem local_test_limit {S : ℕ → Set (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (hl : ∀ m, Local (test (S m))) (h : ∀ x, ∀ᶠ m in atTop, x ∈ S m ↔ x ∈ s) :
    Local (test s) := by
  refine local_limit hl (C := 1) ?_ ?_
  · intro m x
    simp only [test, Set.indicator]
    split <;> norm_num
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [h x] with m hm
    simp [test,Set.indicator,hm]

theorem Box.good.inside {b : Box n} (hb : b.good) : Local (test b.inside) := by
  have heps : ∀ m : ℕ, ∀ i : Fin n, ∃ l h : ℚ,
      b.1 i < l ∧ l < h ∧ h < b.2 i ∧
      (l : ℝ) < b.1 i + 1/(m+1:ℝ) ∧ (b.2 i : ℝ) - 1/(m+1:ℝ) < h := by
    intro m i
    obtain ⟨_,_,_,_,hw,_⟩ := hb
    have h : (b.1 i : ℝ) < b.2 i := Rat.cast_lt.mpr (hw i).2.1
    have hp : (0:ℝ) < 1/(m+1:ℝ) := by positivity
    obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right _ hp))
    obtain ⟨y,hy,hy'⟩ := exists_rat_btwn (max_lt (lt_min_iff.mp hx').1 (sub_lt_self _ hp))
    exact ⟨x,y,Rat.cast_lt.mp hx,Rat.cast_lt.mp (max_lt_iff.mp hy).1,
      Rat.cast_lt.mp hy',(lt_min_iff.mp hx').2,(max_lt_iff.mp hy).2⟩
  choose l h hh using heps
  let c : ℕ → Box n := fun m => (l m,h m)
  refine local_test_limit (S := fun m => {x | (c m).col.contains x}) ?_ ?_
  · intro m
    obtain ⟨δ, hδ, hc⟩ := hb.subbox (c := c m)
      fun i => ⟨(hh m i).1.le,(hh m i).2.1,(hh m i).2.2.1.le⟩
    exact local_box hδ hc
  · intro x
    by_cases hx : x ∈ b.inside
    · simp only [hx, iff_true, Set.mem_ofPred_eq, Column.contains]
      change ∀ᶠ m in atTop, ∀ i : Fin n, (l m i : ℝ) ≤ x i ∧ x i ≤ h m i
      refine eventually_all.mpr fun i => ?_
      have hl := (tendsto_const_nhds (x := (b.1 i : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hu := (tendsto_const_nhds (x := (b.2 i : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at hl
      rw [sub_zero] at hu
      filter_upwards [hl.eventually (gt_mem_nhds (hx i).1), hu.eventually (lt_mem_nhds (hx i).2)]
        with m h1 h2
      exact ⟨((hh m i).2.2.2.1.trans h1).le, (h2.trans (hh m i).2.2.2.2).le⟩
    · refine Eventually.of_forall fun m => ⟨fun hm => ?_, fun hh' => (hx hh').elim⟩
      intro i
      exact ⟨(Rat.cast_lt.mpr (hh m i).1).trans_le (hm i).1,
        (hm i).2.trans_lt (Rat.cast_lt.mpr (hh m i).2.2.1)⟩

def Cell (s : Set (Fin n → ℝ)) : Prop := s = ∅ ∨ ∃ b : Box n, b.good ∧ s = b.inside

theorem Cell.local_test {s : Set (Fin n → ℝ)} (h : Cell s) : Local (test s) := by
  rcases h with rfl | ⟨b,hb,rfl⟩
  · exact local_test_empty
  · exact hb.inside

theorem Cell.inter {s t : Set (Fin n → ℝ)} (hs : Cell s) (ht : Cell t) :
    Cell (s ∩ t) := by
  rcases hs with rfl | ⟨b,hb,rfl⟩
  · exact .inl (Set.empty_inter _)
  rcases ht with rfl | ⟨c,_,rfl⟩
  · exact .inl (Set.inter_empty _)
  let d : Box n := (fun i => max (b.1 i) (c.1 i), fun i => min (b.2 i) (c.2 i))
  have he : b.inside ∩ c.inside = d.inside := by
    ext x
    simp only [Set.mem_inter_iff, Box.inside, d, Set.mem_ofPred_eq, Rat.cast_max, Rat.cast_min,
      max_lt_iff, lt_min_iff]
    simp [forall_and, and_assoc, and_left_comm]
  rw [he]
  rcases Set.eq_empty_or_nonempty d.inside with hem | ⟨x,hx⟩
  · exact .inl hem
  · exact .inr ⟨d, hb.subbox fun i => ⟨le_max_left _ _,
      Rat.cast_lt.mp ((hx i).1.trans (hx i).2), min_le_left _ _⟩, rfl⟩

theorem local_test_union {s t : Set (Fin n → ℝ)}
    (hs : Local (test s)) (ht : Local (test t)) (hi : Local (test (s ∩ t))) :
    Local (test (s ∪ t)) := by
  convert (hs.add ht).sub hi using 1
  funext x
  by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [test, Set.indicator, h, h']

theorem local_test_cells {ι : Type*} (u : Finset ι) (f : ι → Set (Fin n → ℝ))
    (hf : ∀ i ∈ u, Cell (f i)) : Local (test (⋃ i ∈ u, f i)) := by
  induction u using Finset.induction_on generalizing f with
  | empty => simpa using (local_test_empty (n := n))
  | @insert i u hi ih =>
    have hs := hf i (mem_insert_self i u)
    have hu := fun j (hj : j ∈ u) => hf j (mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert]
    refine local_test_union hs.local_test (ih f hu) ?_
    simp only [Set.inter_iUnion]
    exact ih (fun j => f i ∩ f j) (fun j hj => hs.inter (hu j hj))

theorem Box.refine {b : Box n} (hb : b.good) {x : Fin n → ℝ} (hx : x ∈ b.inside)
    {s : Set (Fin n → ℝ)} (hs : IsOpen s) (hxs : x ∈ s) :
    ∃ c : Box n, c.good ∧ x ∈ c.inside ∧ c.inside ⊆ s := by
  obtain ⟨ε,hε,hd⟩ := Metric.isOpen_iff.mp hs x hxs
  have hl : ∀ i, ∃ a : ℚ, max (b.1 i : ℝ) (x i - ε) < a ∧ (a : ℝ) < x i :=
    fun i => exists_rat_btwn (max_lt (hx i).1 (sub_lt_self _ hε))
  have hu : ∀ i, ∃ a : ℚ, x i < a ∧ (a : ℝ) < min (b.2 i : ℝ) (x i + ε) :=
    fun i => exists_rat_btwn (lt_min (hx i).2 (lt_add_of_pos_right _ hε))
  choose l hlow using hl
  choose u hupp using hu
  refine ⟨(l,u), hb.subbox (fun i => ⟨Rat.cast_le.mp (max_lt_iff.mp (hlow i).1).1.le,
    Rat.cast_lt.mp ((hlow i).2.trans (hupp i).1),Rat.cast_le.mp (lt_min_iff.mp (hupp i).2).1.le⟩),
    fun i => ⟨(hlow i).2,(hupp i).1⟩, ?_⟩
  intro y hy
  apply hd
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have h1 : x i - ε < y i := (max_lt_iff.mp (hlow i).1).2.trans (hy i).1
  have h2 : y i < x i + ε := (hy i).2.trans (lt_min_iff.mp (hupp i).2).2
  constructor <;> linarith

theorem local_test_open {s : Set (Fin n → ℝ)} (hs : IsOpen s) :
    Local (test (s ∩ region n)) := by
  let f : Box n → Set (Fin n → ℝ) := fun b =>
    if b.good ∧ b.inside ⊆ s then b.inside else ∅
  have hf : ∀ b, Cell (f b) := by
    intro b
    unfold f
    split
    next h => exact .inr ⟨b,h.1,rfl⟩
    next => exact .inl rfl
  obtain ⟨u,hu⟩ := exists_seq_tendsto (atTop : Filter (Finset (Box n)))
  refine local_test_limit (fun m => local_test_cells (u m) f (fun b _ => hf b)) ?_
  intro x
  by_cases hx : x ∈ s ∩ region n
  · obtain ⟨b,hb,hx'⟩ := hx.2
    obtain ⟨c,hc,hy,hh⟩ := Box.refine hb hx' hs hx.1
    filter_upwards [hu.eventually (eventually_ge_atTop {c})] with m hm
    exact iff_of_true (Set.mem_iUnion₂.mpr ⟨c,hm (mem_singleton_self _),
      by simp only [f,hc,hh,and_self,ite_true]; exact hy⟩) hx
  · refine Eventually.of_forall fun m => ⟨fun hm => ?_, fun h => (hx h).elim⟩
    obtain ⟨c,_,hc⟩ := Set.mem_iUnion₂.mp hm
    unfold f at hc
    split at hc
    next h => exact ⟨h.2 hc,c,h.1,hc⟩
    next => contradiction

theorem local_test_measurable {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    Local (test (s ∩ region n)) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen t ht => exact local_test_open ht
  | compl t _ ht =>
    have hΩ : Local (test (region n)) := by
      simpa using (local_test_open (n := n) isOpen_univ)
    convert hΩ.sub ht using 1
    funext x
    by_cases h : x ∈ t <;> by_cases h' : x ∈ region n <;> simp [test, Set.indicator, h, h']
  | iUnion f hd _ hf =>
    have he (m : ℕ) : Local (test ((⋃ i ∈ range m, f i) ∩ region n)) := by
      induction m with
      | zero => simpa using (local_test_empty (n := n))
      | succ m ih =>
        rw [range_add_one, Finset.set_biUnion_insert, Set.union_inter_distrib_right]
        refine local_test_union (hf m) ih ?_
        have heq : (f m ∩ region n) ∩ ((⋃ i ∈ range m, f i) ∩ region n) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨i,hi,hix⟩ := Set.mem_iUnion₂.mp hx.2.1
          exact Set.disjoint_left.mp (hd (mem_range.mp hi).ne) hix hx.1.1
        rw [heq]
        exact local_test_empty
    refine local_test_limit he fun x => ?_
    by_cases hx : x ∈ (⋃ i, f i) ∩ region n
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.1
      filter_upwards [eventually_gt_atTop i] with m hm
      exact iff_of_true ⟨Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hm,hi⟩,hx.2⟩ hx
    · refine Eventually.of_forall fun m => ⟨fun hm => ?_, fun h => (hx h).elim⟩
      obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hm.1
      exact ⟨Set.mem_iUnion.mpr ⟨i,hi⟩,hm.2⟩

theorem local_simple (f : SimpleFunc (Fin n → ℝ) ℝ) : Local ((region n).indicator f) := by
  have h (a : ℝ) := (local_test_measurable (f.measurableSet_fiber a)).mul a
  convert local_sum (f := fun a x => a * test (f ⁻¹' {a} ∩ region n) x)
    f.range (fun a _ => h a) using 1
  funext x
  rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
  · by_cases hx : x ∈ region n <;> simp [test,Set.indicator,hx]
  · intro a _ ha
    simp [test,Set.indicator,ha.symm]

/-- A measurable column supported on the open admitted region needs no regularity
on its internal walls. Repeated approximation yields one fixed finite list. -/
theorem local_of_measurable {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (hs : ∀ x, f x ≠ 0 → x ∈ region n) : Local f := by
  let g := hm.stronglyMeasurable.approxBounded C
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  refine local_limit (fun m => local_simple (g m)) (C := C) ?_ ?_
  · intro m x
    by_cases hx : x ∈ region n
    · rw [Set.indicator_of_mem hx, ← Real.norm_eq_abs]
      exact hm.stronglyMeasurable.norm_approxBounded_le hc m x
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact hc
  · intro x
    by_cases hx : x ∈ region n
    · simp only [Set.indicator_of_mem hx]
      exact hm.stronglyMeasurable.tendsto_approxBounded_of_norm_le
        (by simpa only [Real.norm_eq_abs] using hb x)
    · have hzero : f x = 0 := by_contra fun h => hx (hs x h)
      simp only [Set.indicator_of_notMem hx, hzero]
      exact tendsto_const_nhds

def available (n : ℕ) : Set (Fin n → ℝ) :=
  domain rough n ∩ region n

theorem measurableSet_available (n : ℕ) : MeasurableSet (available n) :=
  (measurableSet_domain _ _).inter (isOpen_region _).measurableSet

/-- The cost prescribed at the first row where all marked shares are singletons. -/
def subtractLower (g : Weight) (n : ℕ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (available n).indicator (fun z => f z - (1 + g (n+1) (complete z)))

def step (g : Weight) (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Weight :=
  g + lift (subtractLower g n f)
theorem realizable_step {g : Weight} (hg : Realizable g)
    {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hC : ∀ z ∈ domain rough n, |f z| ≤ C) : Realizable (step g n f) := by
  refine hg.add (Local.realize ?_)
  obtain ⟨hgm,D,hD⟩ := hg.1 (n+1)
  refine local_of_measurable (C := |C| + (1+|D|)) ?_ ?_ ?_
  · exact (hm.sub (measurable_const.add
      (hgm.comp continuous_complete.measurable))).indicator (measurableSet_available n)
  · intro z
    by_cases hz : z ∈ available n
    · rw [subtractLower, Set.indicator_of_mem hz]
      have h := abs_add_le (1 : ℝ) (g (n+1) (complete z))
      rw [abs_one] at h
      exact (abs_sub _ _).trans (add_le_add ((hC _ hz.1).trans (le_abs_self C))
        (h.trans (add_le_add le_rfl ((hD _).trans (le_abs_self D)))))
    · rw [subtractLower, Set.indicator_of_notMem hz,abs_zero]
      positivity
  · exact fun z h => (Set.mem_of_indicator_ne_zero h).2
theorem domain_bounds {z : Fin n → ℝ} (hz : z ∈ domain rough n) (i : Fin n) :
    0 ≤ z i ∧ z i ≤ 1 :=
  let h := mem_domain_box (by norm_num [rough,margin] : (0:ℝ) ≤ rough) hz
  ⟨h.1 i,h.2 i⟩

theorem pair_bound (z : Fin 1 → ℝ) (hz : z ∈ domain rough 1) : |pair (z 0)| ≤ 40 := by
  obtain ⟨h0,h1⟩ := domain_bounds hz 0
  unfold pair
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [le_max_left (z 0 - 2/5) 0,
    le_max_left (z 0 - 9/20) 0,
    show max (z 0 - 2/5) 0 ≤ 1 by exact max_le (by linarith) zero_le_one,
    show max (z 0 - 9/20) 0 ≤ 1 by exact max_le (by linarith) zero_le_one]

theorem triple_bound (z : Fin 2 → ℝ) (hz : z ∈ domain rough 2) :
    |triple (z 0) (z 1)| ≤ 80 := by
  obtain ⟨hx,hx'⟩ := domain_bounds hz 0
  obtain ⟨hy,hy'⟩ := domain_bounds hz 1
  have hb (x : ℝ) (h : x ≤ 2) : max x 0 ≤ 2 := max_le h (by norm_num)
  unfold triple
  dsimp only
  rw [abs_le]
  split_ifs
  · constructor <;> linarith
  · constructor <;> linarith [hb (z 0 - 9/40) (by linarith), hb (z 1 - 7/20) (by linarith),
      hb (47/100 - (1 - z 0 - z 1)) (by linarith), hb (1 - z 0 - z 1 - 27/50) (by linarith),
      le_max_right (z 0 - 9/40) 0, le_max_right (z 1 - 7/20) 0,
      le_max_right (47/100 - (1 - z 0 - z 1)) 0, le_max_right (1 - z 0 - z 1 - 27/50) 0]
  · norm_num

def oneMark : Weight := step 0 1 (fun z => pair (z 0))
def twoMarks : Weight := step oneMark 2 (fun z => triple (z 0) (z 1))
def threeMarks : Weight := step twoMarks 3 (fun _ => 0)
def fourMarks : Weight := step threeMarks 4 (fun _ => 0)
def fiveMarks : Weight := step fourMarks 5 (fun _ => 0)

theorem realizable_oneMark : Realizable oneMark :=
  realizable_step realizable_zero pair_meas pair_bound

theorem realizable_twoMarks : Realizable twoMarks :=
  realizable_step realizable_oneMark triple_meas triple_bound

theorem realizable_zero_step {g : Weight} (hg : Realizable g) (n : ℕ) :
    Realizable (step g n (fun _ => 0)) :=
  realizable_step hg measurable_const (C := 0) (fun _ _ => by simp)

/-- Open quantitative question. Computation in numerics/ gives an estimate only. -/
def testCost : ℝ := charge (fourMarks + 1)

theorem witness_given_cost (h : testCost < 1) :
    ∃ cs, (∀ c ∈ cs, admitted margin c) ∧ total rough cs < 1 := by
  have h4 : Realizable fourMarks :=
    realizable_zero_step (realizable_zero_step realizable_twoMarks 3) 4
  obtain ⟨cs,δ,hδ,hc,hc'⟩ := h4.2 1 (bounded_const 1) h
  refine ⟨cs,fun c h => admitted_mono (le_add_of_nonneg_right hδ.le) (hc c h),?_⟩
  simpa [charge,total,mass,correction] using hc'

end
end AdjacentPair.Shares.Trial

namespace NinthRoot
open Finset Filter AdjacentPair AdjacentPair.Shares.Trial
open AdjacentPair.Ord (quantitative)
open scoped Classical

theorem trial_reduction (h : Independent.dirichlet) (hc : testCost < 1) {t : ℝ}
    (ht : rough < t) : Bound t := by
  have hs : 0 < rough := by norm_num [rough,margin]
  have hu : rough < 1/9 := by norm_num [rough,margin]
  obtain ⟨κ,hk,hk'⟩ := _root_.exists_between (lt_min hu ht)
  obtain ⟨hh,hl⟩ := lt_min_iff.mp hk'
  obtain ⟨ξ,hξ,hξ'⟩ := _root_.exists_between (lt_min (sub_pos.mpr hh)
    (show (0:ℝ) < (t-κ)/5 by linarith))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hξ'
  obtain ⟨_,hK,hT⟩ := prefix_of_grh (fun q _ χ _ => h q χ)
  obtain ⟨cs,hcs,htc⟩ := witness_given_cost hc
  obtain ⟨_,_,_,hC,hη,hγ,ho⟩ := quantitative hK hT (by norm_num [margin])
    (by norm_num [margin]) hcs (by norm_num [rough,margin]) le_rfl htc hk hh hξ h1
  have hd := dyadic_of_estimates (hs.trans hk) hs hC hη hγ hξ
    (show 0 < ξ/10 by positivity) (by linarith) (by linarith) ho
  have hb : ∀ᶠ X : ℕ in atTop, ((block X).card:ℝ) ≤ (X:ℝ)^t := by
    filter_upwards [hd,eventually_ge_atTop 1] with X hX hx
    exact hX.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) (by linarith))
  exact ⟨hb,sum_blocks (hs.trans ht) hb⟩

theorem trial_11087 (h : Independent.dirichlet) (hc : testCost < 1) :
    Bound (11087/100000) := trial_reduction h hc (by norm_num [rough,margin])

end NinthRoot
#print axioms NinthRoot.trial_11087
