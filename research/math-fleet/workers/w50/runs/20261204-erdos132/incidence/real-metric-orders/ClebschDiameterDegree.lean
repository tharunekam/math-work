import Mathlib

namespace Erdos132.ClebschDiameterDegree

def digits : List Nat := List.range 16

def banks : List (List Nat) :=
  [[1,8,12,10,15], [2,3,11,7,13], [4,6,5,14,9]]

def population (T : Nat) : Nat := digits.countP (fun i => T.testBit i)

def degree (T i : Nat) (bank : List Nat) : Nat :=
  bank.countP (fun d => T.testBit (i ^^^ d))

def fourNeighbors (T : Nat) : Bool :=
  digits.any fun i => T.testBit i && banks.any (fun bank => decide (4 ≤ degree T i bank))

private def pass (T : Nat) : Bool := decide (population T ≤ 8) || fourNeighbors T

private def block (b : Nat) : Bool :=
  (List.range 256).all (fun r => pass (256*b+r))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked (b : Fin 256) : block b.val = true := by
  fin_cases b <;> decide +kernel

theorem large_has_four (T : Fin 65536) (many : 9 ≤ population T.val) :
    fourNeighbors T.val = true := by
  have bh : T.val / 256 < 256 := by omega
  have rh : T.val % 256 < 256 := Nat.mod_lt _ (by decide)
  have all : (List.range 256).all (fun r => pass (256*(T.val/256)+r)) = true :=
    checked ⟨T.val/256,bh⟩
  have ok := (List.all_eq_true.mp all) (T.val%256) (List.mem_range.mpr rh)
  have norm : 256*(T.val/256)+T.val%256=T.val := by omega
  rw [norm] at ok
  have notSmall : ¬population T.val ≤ 8 := by omega
  simpa [pass, notSmall] using ok

theorem eight_doubles (T : Fin 65536) (sparse : fourNeighbors T.val = false) :
    population T.val ≤ 8 := by
  by_contra tooMany
  have yes := large_has_four T (by omega)
  simpa [sparse] using yes

#print axioms large_has_four
#print axioms eight_doubles

end Erdos132.ClebschDiameterDegree
