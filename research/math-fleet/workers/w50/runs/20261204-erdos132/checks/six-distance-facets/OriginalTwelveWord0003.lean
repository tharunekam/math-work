import OriginalSevenPinTwelveJoin
import PhysicalSevenWord0003
import PhysicalObserverComplete0000
set_option maxRecDepth 100000
namespace Erdos132.PhysicalSevenJoin.Cases
open Erdos132

theorem isolated_0003 : PhysicalSevenJoin.NoTwelveWithCore GramProjection.Cases.p0003 :=
  PhysicalSevenJoin.original_twelve_impossible GramProjection.Cases.p0003 rfl
    GramProjection.Cases.seven_0003_real ⟨ObserverPatterns.CompleteCases.physical_0000,True.intro⟩
end Erdos132.PhysicalSevenJoin.Cases
#print axioms Erdos132.PhysicalSevenJoin.Cases.isolated_0003
