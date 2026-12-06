import ClassifierSym

namespace Cage70.Checker

def symMask4382 : Cert :=
  let n0 : Cert := .deadPoint 34
  let n1 : Cert := .deadPoint 33
  let n2 : Cert := .symSplit 33 4 2 n0 n1
  let n3 : Cert := .deadPoint 32
  let n4 : Cert := .symSplit 32 0 4 n2 n3
  n4

def symMask4382Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 31), (33, 31), (34, 31)]
def symMask4382Absent : List (ℕ × ℕ) := [(31, 31), (32, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symMask4382_checked (b c : Models) :
    checkFrom b c symMask4382 symMask4382Edges symMask4382Absent = true := by
  rfl

end Cage70.Checker
