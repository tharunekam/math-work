import ClassifierSym

namespace Cage70.Checker

def symMask4414 : Cert :=
  let n0 : Cert := .deadPoint 34
  let n1 : Cert := .deadPoint 33
  let n2 : Cert := .symSplit 33 12 2 n0 n1
  let n3 : Cert := .deadPoint 32
  let n4 : Cert := .symSplit 32 8 3 n2 n3
  let n5 : Cert := .symSplit 34 4 2 n4 n0
  let n6 : Cert := .symSplit 33 0 4 n5 n1
  n6

def symMask4414Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 31), (32, 32), (33, 31), (34, 31)]
def symMask4414Absent : List (ℕ × ℕ) := [(31, 31), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symMask4414_checked (b c : Models) :
    checkFrom b c symMask4414 symMask4414Edges symMask4414Absent = true := by
  rfl

end Cage70.Checker
