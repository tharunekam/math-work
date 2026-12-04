import SparseWatchCore

namespace Packing33Pilot.Rup.SparseWatched

private def fromRows (arr : Array Clause) (i : Nat) : Clause := (arr[i]?).getD []

private def db213590 := fromRows #[
  [(3599,false),(3723,false)],
  [(3599,false),(3724,false)],
  [(3721,true),(3723,true),(3724,true),(4901,true)],
  [(3599,false),(3721,true),(4901,true)]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watched213590 : verifiedStep db213590 3 5 = true := by
  decide +kernel

private def deniedControl := fromRows #[[(3599,false),(3723,false)],[(3599,false),(3724,false)],[(3721,true),(3723,true),(3724,true),(4901,true)],[(3599,true)],[(3721,false)],[(4901,false)],[]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watchedTerminalControl : verifyFrom deniedControl 5 1 6 (prefixState deniedControl 6 5) = true := by
  decide +kernel
end Packing33Pilot.Rup.SparseWatched
