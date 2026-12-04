import SevenFixedData

/-!
# Packed certificates with implicit branch candidates

The natural-number varint reader and recursive buffer threading are adapted
from @nocluetoday's FiveHigh.readVar/decodeCert in open-math-agents PR #52334,
immutable source head 437342f54bc5f1b4e2771b7175215298c7bbe742.

This format stores exact cutoff differences and obtains branch primes from
the original checker functions. It does not change sharpCheck or its
soundness theorem. Every decoded certificate must independently pass that
checker. The bound window multiplier is an explicit decoder parameter.
-/

set_option autoImplicit false

namespace SevenFixed.Packing

/-- Read an unsigned base-128 varint from a little-endian natural buffer. -/
def readVar : Nat → Nat → Nat × Nat
  | 0, buf => (0, buf)
  | fuel + 1, buf =>
    let byte := buf % 256
    let rest := buf / 256
    if byte < 128 then (byte, rest) else
      let next := readVar fuel rest
      (byte - 128 + 128 * next.1, next.2)

/-- Insert a natural number into an ordered list, dropping an existing copy.
This structural routine is transparent to kernel reduction. -/
def insertPrime (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q :: qs =>
    if p < q then p :: q :: qs else if p == q then q :: qs else q :: insertPrime p qs

/-- Exactly the candidate branches retained by the computational checker,
sorted and deduplicated for a deterministic packed representation. -/
def branchPrimes (anchor : Nat) (X : List Nat) (N U : Nat) : List Nat :=
  let candidates := rangeCandidates (X.any seedResidues) (opens (anchor := anchor) X) (succProd X) N U
  let known := X.filter (fun q => decide (N ≤ q))
  (candidates.filter (fun p => !fastSkip known (succProd X) X.prod p)).foldl
    (fun out p => insertPrime p out) []

/-- Decode a packed tree. Low-bit tags are: `0`, a terminal node at the current
cutoff; `10`, a hole; `11`, an exact varint cutoff difference followed by one
recursive encoding for each implicitly computed branch prime. Tags are listed
in consumption order, so the first bit is the least significant bit.

Truncation or insufficient fuel cannot bypass the checker: the result is still
an ordinary SharpCert, and a cut is accepted only at an explicitly listed hole.
-/
def decodePacked (anchor windowMultiplier : Nat) :
    Nat → List Nat → Nat → Nat → SharpCert × Nat
  | 0, _, _, buf => (.cut, buf)
  | fuel + 1, X, N, buf =>
    if buf % 2 == 0 then (.node N (windowMultiplier * N) [], buf / 2) else
      let rest := buf / 2
      if rest % 2 == 0 then (.cut, rest / 2) else
        let delta := readVar 24 (rest / 2)
        let U := N + delta.1
        let init : List (Nat × SharpCert) × Nat := ([], delta.2)
        let result := (branchPrimes anchor X N U).foldl (fun state p =>
          let child := decodePacked anchor windowMultiplier fuel (p :: X) (p + 1) state.2
          ((p, child.1) :: state.1, child.2)) init
        (.node U (windowMultiplier * U) result.1.reverse, result.2)

end SevenFixed.Packing
