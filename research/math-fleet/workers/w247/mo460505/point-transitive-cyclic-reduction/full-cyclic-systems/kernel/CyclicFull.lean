prelude
import Init.Data.Array.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.List.Lemmas
import Init.Tactics
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

namespace W247.CyclicFull

def zeroThird : Array Nat := #[0, 112, 62, 105, 13, 103, 29, 125, 15, 129, 46, 38, 69, 4, 77, 8, 99, 43, 67, 58, 79, 22, 21, 127, 92, 86, 116, 122, 31, 6, 35, 28, 80, 88, 50, 30, 123, 89, 11, 114, 82, 65, 93, 17, 81, 78, 10, 72, 101, 115, 34, 91, 96, 85, 74, 100, 70, 121, 19, 113, 131, 108, 2, 119, 76, 41, 84, 18, 109, 12, 56, 73, 47, 71, 54, 94, 64, 14, 45, 20, 32, 44, 40, 117, 66, 53, 25, 97, 33, 37, 107, 51, 24, 42, 75, 106, 52, 87, 128, 16, 55, 48, 130, 5, 110, 3, 95, 90, 61, 68, 104, 132, 1, 59, 39, 49, 26, 83, 126, 63, 124, 57, 27, 36, 120, 7, 118, 23, 98, 9, 102, 60, 111]

def third (a b : Nat) : Nat :=
  (a + zeroThird[(b + 133 - a) % 133]!) % 133

def basePlane : List Nat := [0, 11, 21, 22, 38, 49, 52, 57, 64, 76, 96, 115, 121]

def translate (t : Nat) : List Nat := basePlane.map (fun x => (x+t)%133)

def goodRow (a : Nat) : Bool :=
  (List.range 133).all (fun b =>
    let c := third a b
    c < 133 && c == third b a && third a c == b &&
      (if a == b then c == a else c != a && c != b))

def goodTranslate (t : Nat) : Bool :=
  let P := translate t
  P.length == 13 && decide P.Nodup &&
    P.all (fun a => P.all (fun b => P.contains (third a b)))

def overlapWithBase (t : Nat) : Nat :=
  ((translate t).filter basePlane.contains).length

def translateSeparated (t : Nat) : Bool :=
  t == 0 || overlapWithBase t == 0 || overlapWithBase t == 1 || overlapWithBase t == 3

def allPoints : List Nat := List.range 133

theorem checkedOperation : allPoints.all goodRow = true := by decide +kernel

theorem checkedClosedTranslates : allPoints.all goodTranslate = true := by decide +kernel

theorem checkedTranslateSeparation : allPoints.all translateSeparated = true := by decide +kernel

#print axioms checkedOperation
#print axioms checkedClosedTranslates
#print axioms checkedTranslateSeparation

end W247.CyclicFull
