module

prelude
public import CubicLimitAsymptotics
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.CubicLimitZero
open Set Filter CubicLimitBins CubicLimitAsymptotics
open scoped Topology

private theorem scale_identity (L P v : ℕ) :
    4*(108*4^L*P*v)^3=(4*(108*P)^3)*(v^3*64^L) := by
  have id : ((4:ℕ)^L)^3=64^L := by
    change ((4:ℕ)^L)^3=(4^3)^L
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  calc
    _ = 4*(108*P)^3*(v^3*(4^L)^3) := by ring
    _ = _ := by rw [id]

/-- A B3 set cannot have a nonzero homogeneous cubic counting profile along
any cofinal filter, including the filter of an arbitrary subsequence. -/
theorem tangent_zero {A : Set ℕ} (B3 : NtupleCondition A 3) {F : Filter ℕ}
    [F.NeBot] (cofinal : F≤atTop) {c : ℝ} (lim : CubeTangent A c F) : c=0 := by
  have nonneg : 0≤c := by
    by_contra! neg
    have below : c*(1:ℕ)<0 := by simpa using neg
    have ev := (lim 1 (by decide)).eventually (Iio_mem_nhds below)
    obtain ⟨v,hv⟩ := ev.exists
    exact (not_lt_of_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hv
  by_contra neq
  have cp : 0<c := lt_of_le_of_ne nonneg (Ne.symm neq)
  obtain ⟨P,pbig⟩ := exists_nat_gt (1/c)
  have scaled : 1<c*(P:ℝ) := by
    have a := (div_lt_iff₀ cp).1 pbig
    linarith
  have p : 0<P := by
    by_contra! zero
    have e : P=0 := by omega
    simp [e] at scaled
  let L := 4*(108*P)^3+2
  have cells := dense_cells_of_tangent cofinal lim P L p scaled
  have positive : ∀ᶠ v : ℕ in F, 1≤v :=
    Filter.Eventually.filter_mono cofinal (eventually_ge_atTop 1)
  obtain ⟨v,hv,all⟩ := (positive.and cells).exists
  have packed := capacity_of_counts A B3 L v ((108*4^L*P*v)^3) all
  rw [scale_identity] at packed
  have pos : 0<v^3*64^L := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  change (4*(108*P)^3+2)*(v^3*64^L)≤(4*(108*P)^3)*(v^3*64^L)+1 at packed
  rw [Nat.add_mul] at packed
  omega

theorem cube_limit_zero {A : Set ℕ} (B3 : NtupleCondition A 3) {c : ℝ} (lim : CubeLimit A c) :
    c=0 :=
  tangent_zero B3 (F:=atTop) le_rfl (dilate lim)

theorem normalized_limit_zero (A : Set ℕ) (B3 : NtupleCondition A 3) (c : ℝ)
    (lim : Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 c)) :
    c=0 := by
  have cubes : Tendsto (fun n : ℕ => n^3) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) n)
  apply cube_limit_zero B3
  apply (lim.comp cubes).congr'
  exact Filter.Eventually.of_forall (fun n => by
    change (A∩Icc 1 (n^3)).ncard/((n^3:ℕ):ℝ)^(1/3:ℝ)=((prefix A (n^3)).card:ℝ)/(n:ℝ)
    have root : ((n:ℝ)^3)^(1/3:ℝ)=(n:ℝ) := by
      simpa only [one_div] using
        (Real.pow_rpow_inv_natCast (n:=3) (x:=(n:ℝ)) (by positivity) (by decide))
    rw [card_prefix,Nat.cast_pow,root])

/-- The precise upstream liminf conclusion under the additional hypothesis that
the normalized counts converge to some (unspecified) real number. -/
theorem liminf_of_convergence (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (limit_exists : ∃c : ℝ, Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 c)) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  obtain ⟨c,limit⟩ := limit_exists
  exact limit.liminf_eq.trans (normalized_limit_zero A h_triple c limit)

end Erdos41.CubicLimitZero
#print axioms Erdos41.CubicLimitZero.tangent_zero
#print axioms Erdos41.CubicLimitZero.cube_limit_zero
#print axioms Erdos41.CubicLimitZero.normalized_limit_zero
#print axioms Erdos41.CubicLimitZero.liminf_of_convergence
