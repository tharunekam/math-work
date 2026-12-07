prelude
import BitmaskRules

namespace CyclicHall.RowDAG.Cert.Seed4P43
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def suffix2 : List (List Nat) := []
def suffix1 : List (List Nat) := [9007199254740992, 4194304, 2097152, 36893488147419103232] :: suffix2
def suffix0 : List (List Nat) := [140737488355328, 268435456, 32768, 2361183241434822606848] :: suffix1
private theorem node0 : Judg 1 suffix1 1 32768 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node1 : Judg 1 suffix1 1 268435456 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node2 : Judg 1 suffix1 1 140737488355328 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node3 : Judg 1 suffix1 1 2361183241434822606848 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node4 : Judg 1 suffix0 2 0 := .branch (.count (by decide)) (consAll node2 (consAll node1 (consAll node0 (consAll node3 nilAll))))

theorem root_rejection : Judg 1 suffix0 2 0 := node4
#print axioms root_rejection
end CyclicHall.RowDAG.Cert.Seed4P43
