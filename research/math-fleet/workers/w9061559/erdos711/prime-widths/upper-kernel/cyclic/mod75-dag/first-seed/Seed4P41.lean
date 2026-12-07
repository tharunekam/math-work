prelude
import BitmaskRules

namespace CyclicHall.RowDAG.Cert.Seed4P41
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def suffix3 : List (List Nat) := []
def suffix2 : List (List Nat) := [9007199254740992, 4194304, 524288, 9223372036854775808] :: suffix3
def suffix1 : List (List Nat) := [140737488355328, 268435456, 8192, 590295810358705651712] :: suffix2
def suffix0 : List (List Nat) := [8796093022208, 4294967296, 512, 9444732965739290427392] :: suffix1
private theorem node0 : Judg 1 suffix2 1 512 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node1 : Judg 1 suffix1 1 512 := .branch node0 (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node2 : Judg 1 suffix2 1 4294967296 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node3 : Judg 1 suffix1 1 4294967296 := .branch node2 (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node4 : Judg 1 suffix2 1 8796093022208 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node5 : Judg 1 suffix1 1 8796093022208 := .branch node4 (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node6 : Judg 1 suffix2 1 9444732965739290427392 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node7 : Judg 1 suffix1 1 9444732965739290427392 := .branch node6 (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node8 : Judg 1 suffix2 1 8192 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node9 : Judg 1 suffix2 1 268435456 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node10 : Judg 1 suffix2 1 140737488355328 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node11 : Judg 1 suffix2 1 590295810358705651712 := .branch (.count (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) (consAll (.budget (by decide)) nilAll))))
private theorem node12 : Judg 1 suffix1 2 0 := .branch (.count (by decide)) (consAll node10 (consAll node9 (consAll node8 (consAll node11 nilAll))))
private theorem node13 : Judg 1 suffix0 2 0 := .branch node12 (consAll node5 (consAll node3 (consAll node1 (consAll node7 nilAll))))

theorem root_rejection : Judg 1 suffix0 2 0 := node13
#print axioms root_rejection
end CyclicHall.RowDAG.Cert.Seed4P41
