module
public import RowSharedValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
def removedBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, code => (1 <<< (code % 32768)) + removedBits n (code / 32768)

def intermediateRough (primes : List Nat) (r : Nat) : Nat :=
  primes.foldl (fun prev prime => H2MiddleSweep.nextR prev 31110 prime) r

def intermediateMask (A : Nat) (primes : List Nat) (m : Nat) : Nat :=
  primes.foldl (fun prev prime =>
    let phase := (A + (prime + 1)/2) % prime
    prev &&& (H2Seg.cpat prime (H2Demo.depthOf 32768 prime) (32768+prime) >>> phase)) m



end W844MiddleSlice4_1.RowCertificate
