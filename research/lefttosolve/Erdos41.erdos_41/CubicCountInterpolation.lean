module

prelude
public import CubicSlowVariation
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace Erdos41.CubicCountInterpolation
open Set Filter CubicLimitBins CubicDilationObstruction CubicSlowVariation
open scoped Topology

private theorem has_cube (N : ℕ) : ∃u : ℕ,N≤u^3 := ⟨N,Nat.le_self_pow (by decide) _⟩

noncomputable def ceiling (N : ℕ) := Nat.find (has_cube N)

theorem ceiling_spec (N : ℕ) : N≤(ceiling N)^3 := Nat.find_spec (has_cube N)

theorem ceiling_previous (N : ℕ) (h : 0<ceiling N) : (ceiling N-1)^3<N :=
  Nat.lt_of_not_ge (Nat.find_min (has_cube N) (show ceiling N-1<ceiling N by omega))

theorem ceiling_cofinal : Tendsto ceiling atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^3+1)] with N large
  have hit : N≤(ceiling N)^3 := Nat.find_spec (has_cube N)
  by_contra! too_small
  have cap := Nat.pow_le_pow_left too_small.le 3
  omega

theorem cubert (n : ℕ) : ((n:ℝ)^3)^(1/3:ℝ)=(n:ℝ) := by
  simpa only [one_div] using
    (Real.pow_rpow_inv_natCast (n:=3) (x:=(n:ℝ)) (by positivity) (by decide))

theorem compare (A : Set ℕ) (N : ℕ) (n0 : 1<N) :
    (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)≤2*density A (ceiling N) := by
  let u := ceiling N
  have hit : N≤u^3 := Nat.find_spec (has_cube N)
  have up : 1<u := by
    by_contra! small
    have cube := Nat.pow_le_pow_left small 3
    norm_num at cube
    omega
  have before : (u-1)^3<N := Nat.lt_of_not_ge (Nat.find_min (has_cube N) (show u-1<u by omega))
  have rel : ((((u-1:ℕ):ℝ)^3)^(1/3:ℝ))≤(N:ℝ)^(1/3:ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast before.le
  rw [cubert] at rel
  have approx : (u:ℝ)≤2*(N:ℝ)^(1/3:ℝ) := by
    have twice : (u:ℝ)≤2*((u-1:ℕ):ℝ) := by exact_mod_cast (show u≤2*(u-1) by omega)
    linarith
  have mono : (A∩Icc 1 N).ncard≤count A u := by
    rw [←card_prefix]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a,b,e⟩ := member_prefix.mp hx
    exact member_prefix.mpr ⟨a,b,e.trans hit⟩
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have root : 0<(N:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos nr _
  have ur : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  change ((A∩Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ)≤2*((count A u:ℝ)/(u:ℝ))
  have real_mono : ((A∩Icc 1 N).ncard:ℝ)≤(count A u:ℝ) := by exact_mod_cast mono
  have prod := mul_le_mul_of_nonneg_left approx (Nat.cast_nonneg (count A u) : (0:ℝ)≤count A u)
  rw [←mul_div_assoc,div_le_div_iff₀ root ur]
  exact (mul_le_mul_of_nonneg_right real_mono ur.le).trans (by linarith)

/-- For every set, vanishing counts on perfect cubes imply vanishing counts
at every integer radius. No additive hypothesis is required for interpolation. -/
theorem full_zero_of_cube (A : Set ℕ) (lim : Tendsto (density A) atTop (𝓝 0)) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  have upper : Tendsto (fun N : ℕ => 2*density A (ceiling N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul
      (lim.comp ceiling_cofinal)
  apply tendsto_order.2
  constructor
  · intro a neg
    exact Filter.Eventually.of_forall fun N => lt_of_lt_of_le neg
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro b pos
    have many := upper.eventually (Iio_mem_nhds pos)
    filter_upwards [many,eventually_ge_atTop (2:ℕ)] with N small large
    exact (compare A N (by omega)).trans_lt small

theorem full_zero_of_stability (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (stable : ∀d : ℕ,0<d → StableAt A d) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  full_zero_of_cube A (cube_zero_of_stable A h_triple stable)

theorem liminf_of_stability (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (stable : ∀d : ℕ,0<d → StableAt A d) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 :=
  (full_zero_of_stability A h_triple stable).liminf_eq

end Erdos41.CubicCountInterpolation
#print axioms Erdos41.CubicCountInterpolation.full_zero_of_cube
#print axioms Erdos41.CubicCountInterpolation.full_zero_of_stability
#print axioms Erdos41.CubicCountInterpolation.liminf_of_stability
