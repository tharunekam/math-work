import Init

/-
Bounded pivot search for the E107 numeric replay.  For masks below 2^2048 this
returns the same highest set-bit index as Nat.log2, including zero -> zero.
The generic resolution proof needs no such bound: holds_cut is sound for every
pivot, so an out-of-range mask can affect acceptance but cannot create a false
proof.  No new semantic premise is introduced.
-/

namespace Fleet107

def pivotSearch : Nat → Nat → Nat → Nat
  | 0, _, offset => offset
  | fuel + 1, mask, offset =>
      let shift := (1 : Nat) <<< fuel
      let high := mask >>> shift
      if high == 0 then pivotSearch fuel mask offset
      else pivotSearch fuel high (offset + shift)

def pivotIndex (mask : Nat) : Nat := pivotSearch 11 mask 0

end Fleet107

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Fleet107

def workload : Nat → Nat
  | 0 => 0
  | i + 1 => pivotIndex (((1 : Nat) <<< (1700 + i % 226)) ||| (((1 : Nat) <<< 800) - 1)) + workload i

theorem kernel_workload : workload 128 = 225728 := by decide +kernel

theorem kernel_edges : pivotIndex 0 = 0 ∧ pivotIndex 1 = 0 ∧ pivotIndex (1 <<< 1925) = 1925 ∧ pivotIndex ((1 <<< 1926) - 1) = 1925 ∧ pivotIndex (1 <<< 2047) = 2047 := by decide +kernel

#print axioms kernel_workload
#print axioms kernel_edges
#eval (List.range 2048).all (fun i => pivotIndex (1 <<< i) == i)
