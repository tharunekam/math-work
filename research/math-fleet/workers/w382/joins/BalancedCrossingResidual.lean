import BalancedCrossingCore
import Mutual21Multiplicity

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval Erdos142Interval90.Mutual21

def IncludesRow (s : Nat → Bool) (r : Row) : Prop := ∀ i < 90, site r i = true → s i = true

def ResidualTableCompleteness : Prop :=
  ∀ s : Nat → Bool, count s 0 45 = 21 → count s 45 45 = 21 → PassesOtherProgressions s →
    ∃ r ∈ residualPairs, IncludesRow s r ∨ IncludesRow (Orientation.reflect 90 s) r

theorem balanced_test_of_residual_table (complete : ResidualTableCompleteness) : BalancedPairTest 21 21 := by
  intro s left right preliminary
  by_contra missing
  have free := (split_crossings s).mpr ⟨preliminary,missing⟩
  obtain ⟨r,member,h | h⟩ := complete s left right preliminary
  · exact no_residual_pair member free h
  · exact no_residual_pair member (Orientation.free_reflect free) h

#print axioms balanced_test_of_residual_table
end Erdos142Interval90.BalancedCrossing
