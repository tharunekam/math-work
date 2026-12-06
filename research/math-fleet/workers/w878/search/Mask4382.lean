import Classifier

namespace Cage70.Checker

def mask4382 : Cert :=
  let n0 : Cert := .deadPoint 34
  let n1 : Cert := .deadPoint 33
  let n2 : Cert := .split 33 7 n0 n1
  let n3 : Cert := .split 33 6 n0 n2
  let n4 : Cert := .split 33 5 n0 n3
  let n5 : Cert := .split 33 4 n0 n4
  let n6 : Cert := .split 33 3 n0 n1
  let n7 : Cert := .split 33 2 n0 n6
  let n8 : Cert := .split 33 1 n0 n7
  let n9 : Cert := .split 33 0 n0 n8
  let n10 : Cert := .deadPoint 32
  let n11 : Cert := .split 32 7 n9 n10
  let n12 : Cert := .split 32 6 n9 n11
  let n13 : Cert := .split 32 5 n9 n12
  let n14 : Cert := .split 32 4 n9 n13
  let n15 : Cert := .split 32 3 n5 n14
  let n16 : Cert := .split 32 2 n5 n15
  let n17 : Cert := .split 32 1 n5 n16
  let n18 : Cert := .split 32 0 n5 n17
  n18

def mask4382Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 31), (33, 31), (34, 31)]
def mask4382Absent : List (ℕ × ℕ) := [(31, 31), (32, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4382_checked (b c : Models) :
    checkFrom b c mask4382 mask4382Edges mask4382Absent = true := by
  rfl

end Cage70.Checker
