prelude
import Support26407ZeroFreeData

namespace Support26407ZeroFree

open Repeated41TailRows (PrimeDivisors)

private def witnesses : List (List Nat) :=
  [
    [1, 1, 1, 3, 1231, 3, 17, 3, 47, 3],
    [1, 1, 1, 31, 3, 43, 3, 23, 3, 0],
    [1, 1, 1, 3, 7, 3, 7, 3, 7, 3],
    [1, 1, 3, 5, 3, 5, 3, 5, 3, 5],
    [1, 1, 0, 3, 0, 3, 19559, 3, 73, 3],
    [1, 1, 3, 163, 3, 0, 3, 0, 3, 31],
    [1, 1, 103, 3, 73, 3, 448999, 3, 23, 3],
    [1, 1, 3, 5, 3, 5, 3, 5, 3, 5],
    [1, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [1, 0, 3, 389, 3, 163, 3, 631, 3, 1021],
    [1, 3, 17, 3, 2593, 3, 0, 3, 211433, 3],
    [1, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [1, 3, 0, 3, 1289, 3, 0, 3, 337, 3],
    [1, 0, 3, 3557, 3, 23, 3, 43, 3, 0],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [0, 3, 73, 3, 337, 3, 17, 3, 89, 3],
    [3, 0, 3, 43, 3, 251, 3, 59, 3, 37],
    [0, 3, 17, 3, 0, 3, 23, 3, 881, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 11933, 3, 31, 3, 277, 3, 37, 3, 7057],
    [47, 3, 199, 3, 263399, 3, 1433, 3, 73, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [31, 3, 193, 3, 73, 3, 17, 3, 71, 3],
    [3, 223, 3, 23, 3, 37, 3, 619, 3, 31],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [233, 3, 47, 3, 599, 3, 31, 3, 23, 3],
    [3, 408809, 3, 37, 3, 43, 3, 6372101, 3, 389],
    [0, 3, 113, 3, 23, 3, 11777, 3, 263, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 37, 3, 1999, 3, 2593, 3, 223, 3, 23],
    [31, 3, 17, 3, 47, 3, 0, 3, 0, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [223, 3, 0, 3, 42239, 3, 113, 3, 1543, 3],
    [3, 23, 3, 0, 3, 197, 3, 107, 3, 103165633],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [13367, 3, 0, 3, 593, 3, 17, 3, 73, 3],
    [3, 83, 3, 31, 3, 541831, 3, 43, 3, 367],
    [431, 3, 17, 3, 73, 3, 4127, 3, 479, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 7057, 3, 43, 3, 59, 3, 23, 3, 31],
    [2351, 3, 617, 3, 410489, 3, 28793, 3, 47, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5],
    [127, 3, 298915081, 3, 590844833, 3, 17, 3, 18521, 3],
    [3, 0, 3, 277, 3, 41983, 3, 103, 3, 83],
    [7, 3, 7, 3, 7, 3, 7, 3, 7, 3],
    [3, 5, 3, 5, 3, 5, 3, 5, 3, 5]
  ]

private def cell (a b : Nat) : Bool :=
  let q := 2^a*41^b-1
  let d := ((witnesses[a-1]?).getD [])[b]?.getD 0
  if d = 1 then decide (q≤18128) else if d=0 then decide (q ∈ freeRoots)
    else decide (1<d ∧ d<q ∧ q%d = 0)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem checked : (List.range' 1 52).all (fun a => (List.range 10).all (cell a)) = true := by
  decide +kernel

/-- For every one of the 520 exponent pairs the kernel verifies either the
global floor, a proper divisor of the resulting integer, or catalogue
membership. Fermat pseudoprime completeness is unnecessary for this direction. -/
theorem freeRoots_complete (q a b : Nat) (ha : 0<a) (ha52 : a≤52) (hb : b<10)
    (form : q+1=2^a*41^b) (high : 18128<q) (prime : PrimeDivisors q) : q∈freeRoots := by
  have am : a ∈ List.range' 1 52 := List.mem_range'_1.mpr (by omega)
  have yes := List.all_eq_true.mp (List.all_eq_true.mp checked a am) b (List.mem_range.mpr hb)
  let d := ((witnesses[a-1]?).getD [])[b]?.getD 0
  have eq : 2^a*41^b-1=q := by omega
  change (if d=1 then decide (2^a*41^b-1≤18128) else if d=0 then decide (2^a*41^b-1∈freeRoots)
    else decide (1<d ∧ d<2^a*41^b-1 ∧ (2^a*41^b-1)%d=0)) = true at yes
  rw [eq] at yes
  split at yes
  · have := of_decide_eq_true yes; omega
  · split at yes
    · exact of_decide_eq_true yes
    · obtain ⟨gt,lt,dv⟩ := of_decide_eq_true yes
      rcases prime.2 d (Nat.dvd_of_mod_eq_zero dv) with e | e <;> omega

#print axioms freeRoots_complete
end Support26407ZeroFree
