import ClassifierSym

namespace Cage70.Checker

def symMask4412 : Cert :=
  let n0 : Cert := .deadPoint 34
  let n1 : Cert := .deadPoint 33
  let n2 : Cert := .symSplit 33 12 2 n0 n1
  let n3 : Cert := .deadPoint 32
  let n4 : Cert := .symSplit 32 8 3 n2 n3
  let n5 : Cert := .symSplit 34 4 2 n4 n0
  let n6 : Cert := .symSplit 33 0 4 n5 n1
  let n7 : Cert := .deadLine 32
  let n8 : Cert := .symSplit 8 32 7 n6 n7
  let n9 : Cert := .symSplit 0 32 8 n8 n7
  n9

def symMask4412Edges : List (ℕ × ℕ) := [(31, 33), (31, 34), (32, 31), (32, 32), (33, 31), (34, 31)]
def symMask4412Absent : List (ℕ × ℕ) := [(31, 31), (31, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symMask4412_checked (b c : Models) :
    checkFrom b c symMask4412 symMask4412Edges symMask4412Absent = true := by
  rfl

end Cage70.Checker
