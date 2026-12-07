prelude
import Init.Data.List.Nat.Range
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Count

namespace Erdos132.RegularThirteenWords

structure Row where
  word : Nat
  polygonOrder : Nat
  centerLabel : Nat
  hasCenter : Bool
  original : List Nat
  rotation : List Nat
  labelMap : List Nat

def digit (word i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  (word >>> (3*(a*(25-a)/2+(b-a-1))))%8

def sector (r : Row) (i j : Nat) : Nat :=
  if r.hasCenter && (i==12 || j==12) then r.centerLabel
  else
    let gap := max i j-min i j
    min gap (r.polygonOrder-gap)-1

def Row.checked (r : Row) : Bool :=
  ((List.range 13).all fun i =>
    r.rotation.getD (r.original.getD i 13) 13==i &&
    r.original.getD (r.rotation.getD i 13) 13==i) &&
  ((List.range 13).all fun j => (List.range j).all fun i =>
    r.labelMap.getD (digit r.word (r.original.getD i 13) (r.original.getD j 13)) 8==sector r i j)

def orbit151 : Row := ⟨30768374290079373291504606938789421191324857571732865452409839526464,12,1,true,[0,7,12,3,1,8,10,5,2,4,11,6,9],[0,4,8,3,9,7,11,1,5,12,6,10,2],[3,2,4,0,1,5]⟩
def orbit213 : Row := ⟨23607198909705857174842828062252089201730392842455958701232122808579136,13,6,true,[0,8,7,5,2,3,4,6,9,1,11,10,12],[0,9,4,5,6,3,7,2,1,8,11,10,12],[3,4,5,2,1,0,6]⟩
def orbit214 : Row := ⟨19278895176082021569528104405243011183490422773500940500673974007575616,13,6,false,[0,1,3,8,12,4,7,11,6,5,10,9,2],[0,1,12,2,5,9,8,6,3,11,10,7,4],[0,1,4,3,5,2]⟩

theorem identifies_151 : orbit151.checked=true := by decide +kernel
theorem identifies_213 : orbit213.checked=true := by decide +kernel
theorem identifies_214 : orbit214.checked=true := by decide +kernel

theorem each_edge (r : Row) (ok : r.checked=true) {i j : Nat} (h : i<j) (bound : j<13) :
    r.labelMap.getD (digit r.word (r.original.getD i 13) (r.original.getD j 13)) 8=sector r i j :=
  eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    j (List.mem_range.mpr bound)) i (List.mem_range.mpr h))

end Erdos132.RegularThirteenWords
#print axioms Erdos132.RegularThirteenWords.each_edge
#print axioms Erdos132.RegularThirteenWords.identifies_151
#print axioms Erdos132.RegularThirteenWords.identifies_213
#print axioms Erdos132.RegularThirteenWords.identifies_214
