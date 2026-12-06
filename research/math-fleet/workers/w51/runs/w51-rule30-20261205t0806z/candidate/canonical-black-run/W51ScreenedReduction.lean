import W51ReachableReduction
import W51WallR2ClassClock

/-! Apply Hee-San's black-time reduction to the singleton after
screening candidate observation histories by the exact persistent
inverse classes. The remaining hypothesis is an all-time physical
obstruction for the explicit history representatives of each driver. -/
namespace W51.ScreenedReduction

open W51.ForcedHalf W51.ForcedPacked W51.ForcedWordReduction
open W51.WallHistoryTwins W51.WallR2Representatives

def ScreenedArithmetic : Prop :=
  ∀ p z : Nat, 0<p → 0<z → z<2^p → ∃ n : Nat, ScreenObstruction (digit p z) n

theorem arithmetic_of_histories (screened : ScreenedArithmetic) : Arithmetic := by
  intro p z x positive nonzero size
  let w := digit p z
  obtain ⟨n,test⟩ := screened p z positive nonzero size
  have finite : W51.WallHistoryTwins.FiniteRow x.testBit := by
    refine ⟨x,?_⟩
    intro j high
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=x))
      (Nat.pow_le_pow_of_le (by decide) high))
  obtain ⟨t,on,hit⟩ := enough w n test x.testBit finite
  have real := from_initial w (simulate w x.testBit) x (simulate_evolves w x.testBit)
    (fun _ => rfl) t 0
  exact (W51.ForcedCompanion.separation_iff w x).mpr ⟨t,on,real.symm.trans hit⟩

theorem root_of_histories (screened : ScreenedArithmetic) :
    type_of% @Rule30.centerColumn_not_eventually_periodic := by
  apply W51.ReachableReduction.root_of_reachable
  intro _ x _ p z positive nonzero size
  exact arithmetic_of_histories screened p z x positive nonzero size

/-- Every remaining hypothesis is an eventual parity discrepancy on an
explicit legal diagonal word. The root statement has the pinned exact
singleton signature. -/
theorem root_of_class_clocks
    (test : ∀ p z : Nat, 0<p → 0<z → z<2^p → W51.WallR2ClassClock.ClassObstruction (digit p z)) :
    type_of% @Rule30.centerColumn_not_eventually_periodic := by
  apply root_of_histories
  intro p z hp hz bound
  refine ⟨0,?_⟩
  intro u finite _
  exact (W51.WallR2ClassClock.class_iff (digit p z)).mp (test p z hp hz bound) u finite

#print axioms root_of_class_clocks
#print axioms arithmetic_of_histories
#print axioms root_of_histories
end W51.ScreenedReduction
