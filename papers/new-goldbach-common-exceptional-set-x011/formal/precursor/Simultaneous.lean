import ManyQuant

namespace NinthRoot
open Finset Filter AdjacentPair AdjacentPair.Walk
open AdjacentPair.Ord (wheel wheel_small)
open AdjacentPair.Shares.Fixed (rough rough_pos rough_hi)
open scoped Classical
noncomputable section

/-- An interval of length ceil(X/5) starting at the next mesh point. -/
def start (R j : ℕ) : ℤ := (↑((j+1)*(R+1):ℕ):ℤ)
def finish (X R j : ℕ) : ℤ := start R j + (↑((X+4)/5:ℕ):ℤ)

/-- One bad set for every interval and every reduced split modulo W. -/
def sparse (X W R : ℕ) (c : ℝ) : Finset ℕ :=
  (Ico X (2*X)).filter fun (m : ℕ) => Even m ∧
    ∃ a : ℕ, a < W ∧ ∃ l u : ℤ, (↑((X+4)/5:ℕ):ℤ) + R + 1 ≤ u-l ∧ few X W c m a l u

variable {X W R : ℕ} {c : ℝ}

theorem subgrid {m a l u l' u' : ℤ} (hf : few X W c m a l u)
    (h₁ : l ≤ l') (h₂ : u' ≤ u) (h₃ : (X:ℤ) ≤ 5*(u'-l')) :
    few X W c m a l' u' := by
  obtain ⟨⟨⟨ha,hb,_,hd⟩,⟨he,hf,_,hh⟩,hi⟩,hs⟩ := hf
  refine ⟨⟨⟨by omega,by omega,h₃,hd⟩,⟨by omega,by omega,by omega,hh⟩,by omega⟩,?_⟩
  have hsub : repsIn W m a l' u' ⊆ repsIn W m a l u := by
    intro x hx
    obtain ⟨h,hp⟩ := mem_filter.mp hx
    obtain ⟨h,hr⟩ := mem_filter.mp h
    rw [mem_Icc] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hr⟩,hp⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (sq_nonneg _))
    (by positivity)) hs

theorem cover : sparse X W R c ⊆ (boxes X W R).biUnion (fun p =>
    localBad X W c p.1 (start R p.2) (finish X R p.2)) := by
  intro m hm
  obtain ⟨hm,he,a,ha,l,u,hu,hf⟩ := mem_filter.mp hm
  have hl := hf.1.left.1
  have hu' := hf.1.gap
  have hmx := (mem_Ico.mp hm).2
  let j := l.toNat / (R+1)
  have hj : j ≤ 2*X/(R+1) := Nat.div_le_div_right (by omega)
  have h0 : (a,j) ∈ boxes X W R := mem_product.mpr
    ⟨mem_range.mpr ha,mem_range.mpr (Nat.lt_succ_of_le hj)⟩
  have hs : l ≤ start R j ∧ start R j ≤ l + R + 1 := by
    have h1 : j*(R+1) ≤ l.toNat := Nat.div_mul_le_self _ _
    have h2 : l.toNat < (R+1)*(j+1) := Nat.lt_mul_div_succ _ (by omega : 0 < R+1)
    rw [mul_comm (R+1),Nat.add_mul,one_mul] at h2
    unfold start
    rw [Nat.add_mul,one_mul]
    omega
  refine mem_biUnion.mpr ⟨(a,j),h0,mem_filter.mpr ⟨hm,he,subgrid hf hs.1 ?_ ?_⟩⟩
  · change finish X R j ≤ u
    unfold finish
    omega
  · change (X:ℤ) ≤ 5*(finish X R j - start R j)
    unfold finish
    omega

theorem union_count {b : ℝ} (h : ∀ a l u, ((localBad X W c a l u).card:ℝ) ≤ b) :
    ((sparse X W R c).card:ℝ) ≤ (boxes X W R).card * b := by
  have hh := (card_le_card (cover (X := X) (W := W) (R := R) (c := c))).trans (card_biUnion_le ..)
  apply (Nat.cast_le (α := ℝ)).mpr hh |>.trans
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun p _ => h _ _ _)).trans_eq (by rw [sum_const,nsmul_eq_mul])

def simBound (t σ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    ((sparse X (wheel X) (radius X (σ/2)) c).card:ℝ) ≤ (X:ℝ)^t

theorem simultaneous (h : PrimitiveDirichletLZerosOnLine) {t : ℝ}
    (ht : rough < t) (ht' : t ≤ 1/9) : simBound t ((t-rough)/160) := by
  let κ := rough + (t-rough)/4
  let ξ := (t-rough)/8
  let ρ := (t-rough)/80
  have hk : rough < κ := by unfold κ;linarith
  have hk' : κ < 1/9 := by unfold κ;linarith
  have hξ : 0 < ξ := by unfold ξ;linarith
  have hξ' : ξ < 1/9-κ := by unfold ξ κ;linarith
  have hp : 0 < ρ := by unfold ρ;linarith
  have hp1 : 8*ρ ≤ ξ := by unfold ξ ρ;linarith
  have hp2 : 8*ρ ≤ 1 := by unfold ρ;linarith [rough_pos]
  have hgap : κ+2*ξ+12*ρ ≤ t := by unfold κ ξ ρ;linarith
  obtain ⟨C,η,γ,hc,he,hg,ho⟩ := fixed_estimates h hk hk' hξ hξ'
  obtain ⟨c,hc',hu⟩ := localized (rough_pos.trans hk) rough_pos hc he hg hξ hp hp1 hp2 ho
  refine ⟨c,hc',?_⟩
  filter_upwards [hu,wheel_small (half_pos hp),(growth (half_pos hp)).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hx hw hy hx1
  have hpos : 0 < (X:ℝ) := by positivity
  have hb := box_count hx1 (show 0 < (t-rough)/160/2 by linarith) hw hy
  refine (union_count hx).trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos,← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1)
  push_cast
  unfold ρ at *
  linarith

theorem explicit_sim_grh (h : Independent.dirichlet) :
    simBound (1/9 - 5/10^12) (1/(288*10^12)) := by
  convert simultaneous (fun q _ χ _ => h q χ)
    (t := 1/9 - 5/10^12) (by norm_num [rough,Shares.Fixed.margin]) (by norm_num) using 1
  norm_num [rough,Shares.Fixed.margin]

end
end NinthRoot
#print axioms NinthRoot.simultaneous
#print axioms NinthRoot.explicit_sim_grh
