prelude
import Init.Data.Nat.Bitwise.Basic
import Init.Data.List.Basic
import Init.NotationExtra

namespace PrimeWidth.NarrowData

def count : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n=0 then 0 else count k (n &&& (n-1)) + 1

def lowerCount (width fuel n : Nat) := count fuel (n % 2^width)

/-- A geometric sum of powers of 2, shifted to the first eligible offset. -/
def geometric (p r : Nat) : Nat :=
  let start := (p-r)%p
  let terms := (110-start)/p+1
  ((((1 <<< (p*terms)) - 1) / ((1 <<< p) - 1)) <<< start)

def phases (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, r => geometric p r :: phases p n (r+1)

def row2 := phases 2 2 0
def row3 := phases 3 3 0
def row5 := phases 5 5 0
def row7 := phases 7 7 0
def row11 := phases 11 11 0
def row13 := phases 13 13 0
def row17 := phases 17 17 0
def row19 := phases 19 19 0
def row23 := phases 23 23 0
def row29 := phases 29 29 0
def row31 := phases 31 31 0
def row37 := phases 37 37 0
def row41 := phases 41 41 0
def row43 := phases 43 43 0
def row47 := phases 47 47 0
def row53 := phases 53 53 0
def row59 := phases 59 59 0

def table : List (List Nat) := [row2, row3, row5, row7, row11, row13, row17, row19, row23, row29, row31, row37, row41, row43, row47, row53, row59]

end PrimeWidth.NarrowData
