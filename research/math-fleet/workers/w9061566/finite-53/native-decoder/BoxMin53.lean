import DualInitial53
import DualFinalBox53
import DualStep00
import DualStep01
import DualStep02
import DualStep03
import DualStep04
import DualStep05
import DualStep06
import DualStep07
import DualStep08
import DualStep09
import DualStep10
import DualStep11
import DualStep12
import DualStep13
import DualStep14
import DualStep15
import DualStep16
import DualStep17
import DualStep18
import DualStep19
import DualStep20
import DualStep21
import DualStep22
import DualStep23
import DualStep24
import DualStep25
import DualStep26
import DualStep27
import DualStep28
import DualStep29
import DualStep30
import DualStep31
import DualStep32
import DualStep33
import DualStep34
import DualStep35
import DualStep36
import DualStep37
import DualStep38
import DualStep39
import DualStep40

namespace Erdos28.Sparse53.Cert53

set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

private theorem run_append (s : State) (a b : List Weighted) :
    run s (a ++ b) = run (run s a) b := by
  simp only [run,List.foldl_append]

private theorem partition : ledger =
    batch 0 336 ++
    batch 336 365 ++
    batch 701 40 ++
    batch 741 1 ++
    batch 742 1 ++
    batch 743 1 ++
    batch 744 1 ++
    batch 745 1 ++
    batch 746 663 ++
    batch 1409 1 ++
    batch 1410 7 ++
    batch 1417 1 ++
    batch 1418 7 ++
    batch 1425 1 ++
    batch 1426 1 ++
    batch 1427 11 ++
    batch 1438 1 ++
    batch 1439 22 ++
    batch 1461 1 ++
    batch 1462 1 ++
    batch 1463 1 ++
    batch 1464 1 ++
    batch 1465 1 ++
    batch 1466 16 ++
    batch 1482 1 ++
    batch 1483 1 ++
    batch 1484 1 ++
    batch 1485 1 ++
    batch 1486 1 ++
    batch 1487 1 ++
    batch 1488 1 ++
    batch 1489 19 ++
    batch 1508 1 ++
    batch 1509 1 ++
    batch 1510 1 ++
    batch 1511 1 ++
    batch 1512 1 ++
    batch 1513 1 ++
    batch 1514 1 ++
    batch 1515 1 ++
    batch 1516 1 := by rfl

theorem finalState_eq : finalState = state41 := by
  unfold finalState
  rw [initialState, partition]
  simp only [List.map_append,run_append]
  rw [step00]
  rw [step01]
  rw [step02]
  rw [step03]
  rw [step04]
  rw [step05]
  rw [step06]
  rw [step07]
  rw [step08]
  rw [step09]
  rw [step10]
  rw [step11]
  rw [step12]
  rw [step13]
  rw [step14]
  rw [step15]
  rw [step16]
  rw [step17]
  rw [step18]
  rw [step19]
  rw [step20]
  rw [step21]
  rw [step22]
  rw [step23]
  rw [step24]
  rw [step25]
  rw [step26]
  rw [step27]
  rw [step28]
  rw [step29]
  rw [step30]
  rw [step31]
  rw [step32]
  rw [step33]
  rw [step34]
  rw [step35]
  rw [step36]
  rw [step37]
  rw [step38]
  rw [step39]
  rw [step40]

theorem actual_box : finalState.coeff.boxMin lo hi = -114104894902444616198194649541 := by
  rw [finalState_eq,packedBox]

theorem strict_gap : -((53:ℤ)^2)*(10^26) < finalState.rhs+finalState.coeff.boxMin lo hi := by
  rw [actual_rhs,actual_box]
  norm_num

end Erdos28.Sparse53.Cert53

#print axioms Erdos28.Sparse53.Cert53.strict_gap
