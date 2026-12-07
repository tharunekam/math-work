module
prelude
public import PositivePrefixSchurCells
public import CrossPairCountingDirect

@[expose] public section
namespace Erdos41.OriginalSchurSpread
open scoped BigOperators

noncomputable def count (A : Set Nat) (N : Nat) : Nat := (A∩Set.Icc 1 N).ncard

/-- All integer occupancy thresholds in the first 2r true positive cells. -/
noncomputable def energy (A : Set Nat) (T M r : Nat) : Nat :=
  ∑ k ∈ Finset.range M,
    (3*(PositivePrefixSchurCells.excess A T r (k+1))^2-
      PositivePrefixSchurCells.excess A T r (k+1))*FiniteOccupancyLayers.increment k

/-- A single true parent cannot simultaneously have large positive-prefix
counts and lower-half occupancy spread at too many separated index scales. -/
theorem budget (A : Set Nat) (B : NtupleCondition A 3) (p C T M : Nat) (width : 0<T)
    (K : Finset Nat) (sep : ∀r∈K,∀s∈K,r<s → 2*r≤s)
    (large : ∀r∈K,0<r ∧ 2*r*T≤p*(count A (2*r*T))^3)
    (spread : ∀r∈K,(count A (2*r*T))^3≤C*r*energy A T M r) :
    K.card*(2*T)≤(p*C)*(4*(3*T-2)) := by
  have all : (∑r ∈ K,energy A T M r)≤4*(3*T-2) := by
    unfold energy
    rw [Finset.sum_comm]
    exact PositivePrefixSchurCells.original A B T M width K sep
  have single (r : Nat) (hr : r∈K) : 2*T≤p*C*energy A T M r := by
    have h := (large r hr).2.trans (Nat.mul_le_mul_left p (spread r hr))
    refine Nat.le_of_mul_le_mul_right (c := r) ?_ (large r hr).1
    calc
      (2*T)*r=2*r*T := by ring
      _ ≤ p*(C*r*energy A T M r) := h
      _ = (p*C*energy A T M r)*r := by ring
  have counted := Finset.sum_le_sum (s := K) single
  rw [Finset.sum_const,Nat.nsmul_eq_mul,←Finset.mul_sum] at counted
  exact counted.trans (Nat.mul_le_mul_left (p*C) all)

/-- Arbitrarily many lacunary horizons with observed spread controlling the
full true prefix count force the unrestricted original real liminf to vanish. -/
theorem zero (A : Set Nat) (B : NtupleCondition A 3) (C : Nat)
    (recurrent : ∀ L : Nat,∃ T M : Nat,∃ K : Finset Nat,0<T ∧ L<K.card ∧
      (∀r∈K,∀s∈K,r<s → 2*r≤s) ∧
      ∀r∈K,0<r ∧ (count A (2*r*T))^3≤C*r*energy A T M r) :
    Filter.atTop.liminf (fun N : Nat => (A∩Set.Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  classical
  apply CrossPairCountingDirect.zero_of_all_integer_bounds
  intro p _ n
  obtain ⟨T,M,K,width,many,sep,bal⟩ := recurrent (6*p*C+n)
  let J := K.filter (fun r => n≤2*r*T)
  have sub : J⊆K := Finset.filter_subset _ _
  have few : K \ J⊆Finset.range n := by
    intro r hr
    obtain ⟨inK,absent⟩ := Finset.mem_sdiff.mp hr
    have low : 2*r*T<n := Nat.lt_of_not_ge (fun late => absent (Finset.mem_filter.mpr ⟨inK,late⟩))
    have grow : 2*r≤2*r*T := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*r) width
    exact Finset.mem_range.mpr (by omega)
  have small := Finset.card_le_card few
  rw [Finset.card_range] at small
  have split := Finset.card_sdiff_add_card_eq_card sub
  have numerous : 6*p*C<J.card := by omega
  by_contra none
  have high (r : Nat) (hr : r∈J) : 0<r ∧ 2*r*T≤p*(count A (2*r*T))^3 := by
    refine ⟨(bal r (sub hr)).1,Nat.le_of_not_gt ?_⟩
    intro cheap
    exact none ⟨2*r*T,(Finset.mem_filter.mp hr).2,cheap⟩
  have bound := budget A B p C T M width J (fun r hr s hs => sep r (sub hr) s (sub hs))
    high (fun r hr => (bal r (sub hr)).2)
  have cost : J.card*(2*T)≤(6*p*C)*(2*T) := calc
    _ ≤ (p*C)*(4*(3*T-2)) := bound
    _ ≤ (p*C)*(12*T) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  exact (not_le_of_gt numerous) (Nat.le_of_mul_le_mul_right cost (by omega))

end Erdos41.OriginalSchurSpread
#print axioms Erdos41.OriginalSchurSpread.budget
#print axioms Erdos41.OriginalSchurSpread.zero
