import Classifier

namespace Cage70.Checker

def mask4398 : Cert :=
  let n0 : Cert := .deadLine 34
  let n1 : Cert := .deadLine 33
  let n2 : Cert := .split 15 33 n0 n1
  let n3 : Cert := .split 14 33 n0 n2
  let n4 : Cert := .split 13 33 n0 n3
  let n5 : Cert := .split 12 33 n0 n4
  let n6 : Cert := .split 11 33 n0 n1
  let n7 : Cert := .split 10 33 n0 n6
  let n8 : Cert := .split 9 33 n0 n7
  let n9 : Cert := .split 8 33 n0 n8
  let n10 : Cert := .deadLine 32
  let n11 : Cert := .split 15 32 n9 n10
  let n12 : Cert := .split 14 32 n9 n11
  let n13 : Cert := .split 13 32 n9 n12
  let n14 : Cert := .split 12 32 n9 n13
  let n15 : Cert := .split 11 32 n5 n14
  let n16 : Cert := .split 10 32 n5 n15
  let n17 : Cert := .split 9 32 n5 n16
  let n18 : Cert := .split 8 32 n5 n17
  let n19 : Cert := .split 7 34 n18 n0
  let n20 : Cert := .split 6 34 n18 n19
  let n21 : Cert := .split 5 34 n18 n20
  let n22 : Cert := .split 4 34 n18 n21
  let n23 : Cert := .split 3 34 n18 n0
  let n24 : Cert := .split 2 34 n18 n23
  let n25 : Cert := .split 1 34 n18 n24
  let n26 : Cert := .split 0 34 n18 n25
  let n27 : Cert := .split 7 33 n26 n1
  let n28 : Cert := .split 6 33 n26 n27
  let n29 : Cert := .split 5 33 n26 n28
  let n30 : Cert := .split 4 33 n26 n29
  let n31 : Cert := .split 3 33 n22 n30
  let n32 : Cert := .split 2 33 n22 n31
  let n33 : Cert := .split 1 33 n22 n32
  let n34 : Cert := .split 0 33 n22 n33
  n34

def mask4398Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 32), (33, 31), (34, 31)]
def mask4398Absent : List (ℕ × ℕ) := [(31, 31), (32, 31), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4398_checked (b c : Models) :
    checkFrom b c mask4398 mask4398Edges mask4398Absent = true := by
  rfl

end Cage70.Checker
