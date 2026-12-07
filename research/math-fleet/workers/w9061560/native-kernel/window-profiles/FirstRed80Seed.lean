prelude
import SeedRole3
import P80FastW0270
namespace OMA.GreenP110Replay
open OMA.W315FirstRed
theorem FirstRed80_seed : ClosedState 218 (SourceH3.red4, SourceH3.blue4) :=
  OMA.W315FirstRed.Window.Fast.P80Fast.closed
#print axioms FirstRed80_seed
end OMA.GreenP110Replay
