import ClassifierDual
import M4382Join
import M4398Join
import M4412Join
import M4414Join
import M4459Join
import M4702Join

/-! Exact closed mask implications. Session sess-20261210-0059-a615. -/
namespace Cage70.Checker
open CageWitness.Examples

theorem classified4382 : ClassifiesMask b c 4382 :=
  classifiesMask_of_checked 4382 (exactProgram 0) verifiedProgram4382

theorem classified4398 : ClassifiesMask b c 4398 :=
  classifiesMask_of_checked 4398 (exactProgram 3) verifiedProgram4398

theorem classified4412 : ClassifiesMask b c 4412 :=
  classifiesMask_of_checked 4412 (exactProgram 4) verifiedProgram4412

theorem classified4414 : ClassifiesMask b c 4414 :=
  classifiesMask_of_checked 4414 (exactProgram 5) verifiedProgram4414

theorem classified4459 : ClassifiesMask b c 4459 :=
  classifiesMask_of_checked 4459 (exactProgram 7) verifiedProgram4459

theorem classified4702 : ClassifiesMask b c 4702 :=
  classifiesMask_of_checked 4702 (exactProgram 17) verifiedProgram4702

theorem classified4669 : ClassifiesMask b c 4669 :=
  classifiesMask_of_dual (m := 4459) (by decide) classified4459

theorem classified4954 : ClassifiesMask b c 4954 :=
  classifiesMask_of_dual (m := 4702) (by decide) classified4702

end Cage70.Checker
#print axioms Cage70.Checker.classified4382
#print axioms Cage70.Checker.classified4398
#print axioms Cage70.Checker.classified4412
#print axioms Cage70.Checker.classified4414
#print axioms Cage70.Checker.classified4459
#print axioms Cage70.Checker.classified4669
#print axioms Cage70.Checker.classified4702
#print axioms Cage70.Checker.classified4954
