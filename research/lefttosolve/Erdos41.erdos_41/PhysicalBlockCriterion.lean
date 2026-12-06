module

prelude
public import PhysicalBlockBounds

@[expose] public section
namespace Erdos41.PhysicalBlockCriterion
open Set Filter CubicCountInterpolation PhysicalBlockBounds BilateralCountingEquivalence
open scoped Topology

/-- Arbitrarily large cutoffs omit a pair of opposite macroscopic raw-prime
excursions, for every fixed choice of threshold and comparison constant. -/
def Quiet (A : Set ℕ) : Prop :=
  ∀D : ℕ,0<D → ∀ε : ℝ,0<ε → ∀m : ℕ,∃N : ℕ,m≤N ∧ ¬Blocks A D ε N

private theorem bounded (A : Set ℕ) (B3 : NtupleCondition A 3) :
    ∀ᶠ N : ℕ in atTop,normalized A N≤12 := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N big
  have h := compare A N (by omega)
  change normalized A N≤_ at h
  have b := TwoDilationCounting.density_bound A B3 (ceiling N)
  linarith

theorem quiet_of_liminf (A : Set ℕ) (B3 : NtupleCondition A 3)
    (zero : Filter.atTop.liminf (normalized A)=0) : Quiet A := by
  intro D dp ε ep m
  let K := 3*D
  let R := 6*D^2
  have kp : 0<K := by unfold K; omega
  have rp : 0<R := Nat.mul_pos (by decide) (Nat.pow_pos dp)
  have rr : 0<(R:ℝ) := by exact_mod_cast rp
  have small : Filter.atTop.liminf (normalized A)<ε/(R:ℝ) := by rw [zero]; positivity
  have frequent := Filter.frequently_lt_of_liminf_lt
    (Filter.IsCoboundedUnder.of_frequently_le (bounded A B3).frequently) small
  obtain ⟨M,late,low⟩ := Filter.frequently_atTop.mp frequent ((m+1)*K)
  let N := M/K
  have beyond : m+1≤N := (Nat.le_div_iff_mul_le kp).mpr late
  have np : 0<N := by omega
  have lower : K*N≤M := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self M K
  have rem := Nat.mod_lt M kp
  have dec := Nat.div_add_mod M K
  have upper : M<(N+1)*K := by
    change K*N+M%K=M at dec
    nlinarith only [rem,dec]
  have approx : N+1≤2*N := by omega
  have hi : M≤(6*D)*N := calc
    M ≤ (N+1)*K := upper.le
    _ ≤ (2*N)*K := Nat.mul_le_mul_right _ approx
    _ = (6*D)*N := by unfold K; ring
  refine ⟨N,by omega,?_⟩
  intro blocks
  have contradiction := from_blocks A D N M ε np lower hi blocks
  change ε≤(R:ℝ)*normalized A M at contradiction
  have less := (lt_div_iff₀ rr).mp low
  nlinarith only [contradiction,less]

theorem liminf_of_quiet (A : Set ℕ) (B3 : NtupleCondition A 3) (quiet : Quiet A) :
    Filter.atTop.liminf (normalized A)=0 := by
  have frequent (b : ℝ) (bp : 0<b) : ∃ᶠ N : ℕ in atTop,normalized A N≤b := by
    obtain ⟨P,pick⟩ := exists_nat_gt (1/b)
    have grow := (div_lt_iff₀ bp).mp pick
    have pp : 0<P := by
      by_contra! z
      have eq : P=0 := by omega
      simp [eq] at grow
    have pr : 0<(P:ℝ) := by exact_mod_cast pp
    obtain ⟨D,ε,dp,ep,all⟩ := PhysicalDenseCutoff.intervals P pp
    apply Filter.frequently_atTop.mpr
    intro m
    obtain ⟨N,late,absent⟩ := quiet D dp ε ep (max m D)
    have undense : ¬1≤(P:ℝ)*normalized A N := fun h =>
      absent (all A B3 N ((le_max_right m D).trans late) h)
    refine ⟨N,(le_max_left m D).trans late,?_⟩
    apply (mul_le_mul_left pr).mp
    exact (lt_of_not_ge undense).le.trans grow.le
  apply le_antisymm
  · apply Filter.liminf_le_of_le ⟨0,Filter.Eventually.of_forall (normalized_nonneg A)⟩
    intro b hb
    by_contra! pos
    obtain ⟨N,low,high⟩ := ((frequent (b/2) (by linarith)).and_eventually hb).exists
    linarith
  · exact Filter.le_liminf_of_le
      (Filter.IsCoboundedUnder.of_frequently_le (frequent 1 (by norm_num)))
      (Filter.Eventually.of_forall (normalized_nonneg A))

/-- An exact physical-integer characterization of the upstream conclusion. -/
theorem liminf_iff (A : Set ℕ) (B3 : NtupleCondition A 3) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 ↔ Quiet A :=
  ⟨quiet_of_liminf A B3,liminf_of_quiet A B3⟩

end Erdos41.PhysicalBlockCriterion
#print axioms Erdos41.PhysicalBlockCriterion.liminf_iff
