prelude
import Init.Data.List.Basic
import Init.Data.Nat.Div.Basic
import Init.Tactics

namespace MO515077.Kernel2048

structure Matrix where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

inductive Mark where
  | plusT | minusT | plusS | minusS
  deriving DecidableEq

def next (x : Matrix) : Mark → Matrix
  | .plusT => ⟨x.a, (x.a+x.b)%2048, x.c, (x.c+x.d)%2048⟩
  | .minusT => ⟨x.a, (x.b+2048-x.a)%2048, x.c, (x.d+2048-x.c)%2048⟩
  | .plusS => ⟨x.b, (2048-x.a)%2048, x.d, (2048-x.c)%2048⟩
  | .minusS => ⟨(2048-x.b)%2048, x.a, (2048-x.d)%2048, x.c⟩

def evaluate (word : List Mark) : Matrix := word.foldl next ⟨1,0,0,1⟩

def word1 : List Mark := [.minusT, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .minusS, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT]

set_option maxRecDepth 4096 in
theorem evaluated1 : word1.length = 54 ∧ evaluate word1 = (⟨1, 0, 1024, 1⟩ : Matrix) := by decide
#print axioms evaluated1

def word2 : List Mark := [.minusS, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .plusS, .minusT, .minusT, .plusS, .plusT, .plusT, .plusS, .minusT]

set_option maxRecDepth 4096 in
theorem evaluated2 : word2.length = 54 ∧ evaluate word2 = (⟨1, 1024, 0, 1⟩ : Matrix) := by decide
#print axioms evaluated2

def word3 : List Mark := [.minusT, .minusT, .minusT, .minusT, .minusT, .minusS, .minusT, .minusT, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusT, .minusT, .minusT, .plusS, .minusT, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS]

set_option maxRecDepth 4096 in
theorem evaluated3 : word3.length = 50 ∧ evaluate word3 = (⟨1, 1024, 1024, 1⟩ : Matrix) := by decide
#print axioms evaluated3

def word4 : List Mark := [.minusT, .minusT, .minusT, .minusT, .minusT, .minusS, .minusT, .minusT, .minusT, .minusS, .plusT, .plusT, .minusS, .minusT, .minusT, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .minusT, .minusT, .minusT, .minusT, .plusS]

set_option maxRecDepth 4096 in
theorem evaluated4 : word4.length = 52 ∧ evaluate word4 = (⟨1025, 0, 0, 1025⟩ : Matrix) := by decide
#print axioms evaluated4

def word5 : List Mark := [.minusT, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusS, .plusT, .plusT, .minusS, .minusT, .minusT, .minusS, .minusT, .minusT, .minusT, .minusT, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .plusS, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS]

set_option maxRecDepth 4096 in
theorem evaluated5 : word5.length = 50 ∧ evaluate word5 = (⟨1025, 0, 1024, 1025⟩ : Matrix) := by decide
#print axioms evaluated5

def word6 : List Mark := [.minusT, .minusT, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS, .plusT, .plusT, .plusS, .minusT, .minusT, .plusS, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusT, .plusS]

set_option maxRecDepth 4096 in
theorem evaluated6 : word6.length = 50 ∧ evaluate word6 = (⟨1025, 1024, 0, 1025⟩ : Matrix) := by decide
#print axioms evaluated6

def word7 : List Mark := [.plusS, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .plusT, .minusS, .minusT, .minusT, .minusT, .minusS, .plusT, .plusT, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusS, .minusT, .minusT, .plusS, .plusT, .plusT, .plusT, .plusS, .minusT, .minusT, .minusT, .minusT, .minusT, .minusT, .plusS, .plusT, .plusT, .plusS, .minusT]

set_option maxRecDepth 4096 in
theorem evaluated7 : word7.length = 54 ∧ evaluate word7 = (⟨1025, 1024, 1024, 1025⟩ : Matrix) := by decide
#print axioms evaluated7

end MO515077.Kernel2048
