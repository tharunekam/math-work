prelude
import SeedRole3
import P78SparseClosed

namespace OMA.GreenP110Replay
open OMA.W315FirstRed

theorem FirstRed78_seed : ClosedState 218 (SourceH3.red3, SourceH3.blue3) :=
  OMA.W315FirstRed.Window.Fast.P78Sparse.closed

#print axioms FirstRed78_seed
end OMA.GreenP110Replay
