import GroupBasis
namespace W40IntervalAlgebra
open W40WaveTape W40PackedBoard W40Joint W40TrieFastSweep

def evolve (start count : Nat) (old : Board) : Board :=
  sweepFast ((W40RiceTape.span start count).map read) mask old

def ordered : Nat → Board
  | 0 => initial.val
  | n+1 => sweepFast ((W40RiceTape.piece n).map read) mask (ordered n)

theorem fold_append (a b : List (List Lit)) (m : Nat) (x : Board) :
    sweepFast (a ++ b) m x = sweepFast b m (sweepFast a m x) := by
  simp only [sweepFast, List.foldl_append]

theorem span_succ (start n : Nat) :
    W40RiceTape.span start (n+1) = W40RiceTape.span start n ++ W40RiceTape.piece (start+n) := by
  simp [W40RiceTape.span, List.range_succ]

theorem segment (start count : Nat) : evolve start count (ordered start) = ordered (start+count) := by
  induction count with
  | zero => simp [evolve, W40RiceTape.span, sweepFast]
  | succ n ih =>
    unfold evolve at ih ⊢
    rw [span_succ, List.map_append, fold_append, ih]
    rfl

end W40IntervalAlgebra
#print axioms W40IntervalAlgebra.segment
