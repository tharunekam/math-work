import ClassifierSym

namespace Cage70.Checker

def symMask4398 : Cert :=
  let n0 : Cert := .deadLine 34
  let n1 : Cert := .deadLine 33
  let n2 : Cert := .symSplit 12 33 6 n0 n1
  let n3 : Cert := .deadLine 32
  let n4 : Cert := .symSplit 8 32 7 n2 n3
  let n5 : Cert := .symSplit 4 34 6 n4 n0
  let n6 : Cert := .symSplit 0 33 8 n5 n1
  let n7 : Cert := .deadPoint 34
  let n8 : Cert := .symSplit 34 4 2 n6 n7
  let n9 : Cert := .symSplit 34 10 1 n8 n7
  let n10 : Cert := .deadPoint 33
  let n11 : Cert := .symSplit 33 12 2 n9 n10
  let n12 : Cert := .symSplit 34 12 2 n6 n7
  let n13 : Cert := .symSplit 34 10 1 n6 n7
  let n14 : Cert := .split 34 9 n6 n13
  let n15 : Cert := .symSplit 33 12 2 n14 n10
  let n16 : Cert := .symSplit 33 10 1 n12 n15
  let n17 : Cert := .symSplit 34 4 2 n16 n7
  let n18 : Cert := .split 34 8 n6 n14
  let n19 : Cert := .symSplit 33 12 2 n18 n10
  let n20 : Cert := .symSplit 33 10 1 n12 n19
  let n21 : Cert := .split 33 9 n12 n20
  let n22 : Cert := .symSplit 34 4 2 n21 n7
  let n23 : Cert := .symSplit 33 10 1 n6 n10
  let n24 : Cert := .symSplit 34 12 2 n23 n7
  let n25 : Cert := .symSplit 33 12 2 n6 n10
  let n26 : Cert := .split 33 9 n6 n23
  let n27 : Cert := .symSplit 34 12 2 n26 n7
  let n28 : Cert := .symSplit 34 10 1 n25 n27
  let n29 : Cert := .split 33 8 n6 n26
  let n30 : Cert := .symSplit 34 12 2 n29 n7
  let n31 : Cert := .symSplit 34 10 1 n25 n30
  let n32 : Cert := .split 34 9 n25 n31
  let n33 : Cert := .symSplit 34 2 1 n32 n7
  let n34 : Cert := .split 34 1 n28 n33
  let n35 : Cert := .split 34 0 n24 n34
  let n36 : Cert := .symSplit 33 4 2 n35 n10
  let n37 : Cert := .symSplit 33 2 1 n22 n36
  let n38 : Cert := .split 33 1 n17 n37
  let n39 : Cert := .split 33 0 n11 n38
  let n40 : Cert := .deadPoint 32
  let n41 : Cert := .symSplit 32 8 3 n39 n40
  let n42 : Cert := .symSplit 32 0 4 n41 n40
  n42

def symMask4398Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 32), (33, 31), (34, 31)]
def symMask4398Absent : List (ℕ × ℕ) := [(31, 31), (32, 31), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symMask4398_checked (b c : Models) :
    checkFrom b c symMask4398 symMask4398Edges symMask4398Absent = true := by
  rfl

end Cage70.Checker
