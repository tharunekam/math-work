import MathFleet.W114.StreamPrices47
import MathFleet.W114.Branch47Data

/-! Verify the first 847-state zero-three cut independently of positive-row typeclass
elaboration. The equality also checks that all 618 nonterminal records end at the
next certified packet position. -/
namespace MathFleet.W114.ZeroCutKernel

open MathFleet.W114.Stream47 MathFleet.W114.ZeroThree

private def root : ZeroThree.State := (39, 6007, 35184372088832, [6007,113,103,43,1951])
private def before : Position := ⟨2060,136,765,791⟩
private def afterCut : Position := ⟨3685,200,1383,1408⟩

private abbrev replay :=
  checkPolicyWith true [] (zeroPolicy Branch47Data.packet) (fun _ cursor => cursor)
    root.1 root.2.1 root.2.2.1 root.2.2.2 8192 before

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checked : replay = (true, afterCut) := by decide +kernel

theorem firstCut_valid : StateValid root :=
  verifyOrderedChunk root [] (zeroPolicy Branch47Data.packet) (fun _ cursor => cursor)
    8192 before (congrArg Prod.fst checked)

end MathFleet.W114.ZeroCutKernel
