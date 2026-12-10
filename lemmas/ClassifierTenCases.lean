import ClassifierEightCases
import HallM4732Join

/-! The first complete Hall case and its transpose.
Session sess-20261210-0059-a615. -/
namespace Cage70.Checker
open CageWitness.Examples

theorem classified4732 : ClassifiesMask b c 4732 :=
  fun _ h ht hm => classify4732 h ht hm

theorem classified4970 : ClassifiesMask b c 4970 :=
  classifiesMask_of_dual (m := 4732) (by decide) classified4732

end Cage70.Checker
#print axioms Cage70.Checker.classified4732
#print axioms Cage70.Checker.classified4970
