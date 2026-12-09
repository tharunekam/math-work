module
prelude
public import SupplierRoot9570
public import Support53791RuleBand0
public import Support53791RuleBand1
public import Support53791RuleBand2
public import Support53791RuleBand3
public import Support53791RuleBand4
public import Support53791RuleBand5
public import Support53791RuleBand6
public import Support53791RuleBand7
public import Support53791RuleBand8
public import Support53791RuleBand9

public section
set_option exponentiation.threshold 65536

namespace Erdos1052.Support53791.Instance
namespace FastSupplier

private theorem allRows : Good 0 305 :=
  glue (glue (glue good0 good1) (glue good2 good3))
    (glue (glue good4 good5) (glue (glue good6 good7) (glue good8 good9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rootCheck : globalOK fast = true := rootChecked9570

end FastSupplier

/-- A physical catalogue support satisfies every closure and exclusion rule of the 53791 search. -/
theorem supplierRules {actual : Nat} (physical : SupplierLaws supplierData actual) :
    RuleSound actual initial blocked need ban down := FastSupplier.validRules FastSupplier.allRows FastSupplier.rootCheck physical

end Erdos1052.Support53791.Instance

#print axioms Erdos1052.Support53791.Instance.supplierRules
