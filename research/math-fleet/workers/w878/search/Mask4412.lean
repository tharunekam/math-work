import Classifier

namespace Cage70.Checker

def mask4412 : Cert :=
  let n0 : Cert := .deadPoint 34
  let n1 : Cert := .deadPoint 33
  let n2 : Cert := .split 33 15 n0 n1
  let n3 : Cert := .split 33 14 n0 n2
  let n4 : Cert := .split 33 13 n0 n3
  let n5 : Cert := .split 33 12 n0 n4
  let n6 : Cert := .split 33 11 n0 n1
  let n7 : Cert := .split 33 10 n0 n6
  let n8 : Cert := .split 33 9 n0 n7
  let n9 : Cert := .split 33 8 n0 n8
  let n10 : Cert := .deadPoint 32
  let n11 : Cert := .split 32 15 n9 n10
  let n12 : Cert := .split 32 14 n9 n11
  let n13 : Cert := .split 32 13 n9 n12
  let n14 : Cert := .split 32 12 n9 n13
  let n15 : Cert := .split 32 11 n5 n14
  let n16 : Cert := .split 32 10 n5 n15
  let n17 : Cert := .split 32 9 n5 n16
  let n18 : Cert := .split 32 8 n5 n17
  let n19 : Cert := .split 34 7 n18 n0
  let n20 : Cert := .split 34 6 n18 n19
  let n21 : Cert := .split 34 5 n18 n20
  let n22 : Cert := .split 34 4 n18 n21
  let n23 : Cert := .split 34 3 n18 n0
  let n24 : Cert := .split 34 2 n18 n23
  let n25 : Cert := .split 34 1 n18 n24
  let n26 : Cert := .split 34 0 n18 n25
  let n27 : Cert := .split 33 7 n26 n1
  let n28 : Cert := .split 33 6 n26 n27
  let n29 : Cert := .split 33 5 n26 n28
  let n30 : Cert := .split 33 4 n26 n29
  let n31 : Cert := .split 33 3 n22 n30
  let n32 : Cert := .split 33 2 n22 n31
  let n33 : Cert := .split 33 1 n22 n32
  let n34 : Cert := .split 33 0 n22 n33
  n34

def mask4412Edges : List (ℕ × ℕ) := [(31, 33), (31, 34), (32, 31), (32, 32), (33, 31), (34, 31)]
def mask4412Absent : List (ℕ × ℕ) := [(31, 31), (31, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4412_checked (b c : Models) :
    checkFrom b c mask4412 mask4412Edges mask4412Absent = true := by
  rfl

end Cage70.Checker
