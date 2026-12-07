prelude
import TwoChartExtrema

namespace Erdos132.MinimalNineCover
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

private theorem extrema00 : rows00.all extremalGood=true := by decide +kernel
private theorem extrema01 : rows01.all extremalGood=true := by decide +kernel
private theorem extrema02 : rows02.all extremalGood=true := by decide +kernel
private theorem extrema03 : rows03.all extremalGood=true := by decide +kernel
private theorem extrema04 : rows04.all extremalGood=true := by decide +kernel
private theorem extrema05 : rows05.all extremalGood=true := by decide +kernel
private theorem extrema06 : rows06.all extremalGood=true := by decide +kernel
private theorem extrema07 : rows07.all extremalGood=true := by decide +kernel
private theorem extrema08 : rows08.all extremalGood=true := by decide +kernel
private theorem extrema09 : rows09.all extremalGood=true := by decide +kernel
private theorem extrema10 : rows10.all extremalGood=true := by decide +kernel
private theorem extrema11 : rows11.all extremalGood=true := by decide +kernel
private theorem extrema12 : rows12.all extremalGood=true := by decide +kernel
private theorem extrema13 : rows13.all extremalGood=true := by decide +kernel
private theorem extrema14 : rows14.all extremalGood=true := by decide +kernel
private theorem extrema15 : rows15.all extremalGood=true := by decide +kernel
private theorem extrema16 : rows16.all extremalGood=true := by decide +kernel
private theorem extrema17 : rows17.all extremalGood=true := by decide +kernel
private theorem extrema18 : rows18.all extremalGood=true := by decide +kernel

theorem bank_extrema : bank.all extremalGood=true := by
  simp only [bank,List.all_append,extrema00,extrema01,extrema02,extrema03,extrema04,extrema05,extrema06,extrema07,extrema08,extrema09,extrema10,extrema11,extrema12,extrema13,extrema14,extrema15,extrema16,extrema17,extrema18,Bool.true_and]
end Erdos132.MinimalNineCover
#print axioms Erdos132.MinimalNineCover.bank_extrema
