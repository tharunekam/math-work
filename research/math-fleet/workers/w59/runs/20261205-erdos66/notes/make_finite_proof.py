"""Generate a pinned Lean verification file from a finite search certificate."""
import hashlib
import json
import math
from pathlib import Path
import sys

source = Path(sys.argv[1])
raw = source.read_bytes()
record = json.loads(raw)
points = record["elements"]
horizon = record["horizon"]
assert record["target"] == "e66-log2-v1"
assert points == sorted(set(points)) and all(0 <= p < horizon for p in points)
assert 64 < horizon
width = max(1, len(points).bit_length())
square = sum(1 << (width * p) for p in points) ** 2
mask = (1 << width) - 1
for n in range(64, horizon):
    k = (n + 1).bit_length() - 1
    radius = 2 * (math.isqrt(k - 1) + 1)
    count = square >> (width * n) & mask
    assert abs(count - 2 * k) <= radius, n
digits = ",\n  ".join(", ".join(map(str, points[i:i + 15])) for i in range(0, len(points), 15))
pages = (horizon - 64 + 511) // 512
print(f'''import XPackedSquare
import DyadicEnvelope

/-! Kernel verification of the finite certificate with exclusive horizon {horizon}.
Input SHA-256: {hashlib.sha256(raw).hexdigest()}. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates.Witness{horizon}

private def values : List ℕ := [{digits}]

set_option maxRecDepth 50000 in
private theorem no_repeats : (values : Multiset ℕ).Nodup := by decide +kernel

def support : Finset ℕ := ⟨(values : Multiset ℕ), no_repeats⟩

private def square : ℕ := {hex(square)}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem square_exact : packedSupport support (2^{width}) ^ 2 = square := by decide +kernel

private theorem room : support.card < 2^{width} := by decide +kernel

private def row (n : ℕ) : ℕ := (square >>> ({width}*n)) &&& {mask}

private abbrev envelope (n : ℕ) : Prop :=
  let k := (n+1).log2
  let radius := 2*(Nat.sqrt (k-1)+1)
  2*k ≤ row n + radius ∧ row n ≤ 2*k + radius

-- The nested finite types keep kernel recursion depth independent of the horizon.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem all_blocks : ∀ a : Fin {pages}, ∀ b : Fin 8, ∀ i : Fin 64,
    let n := 64+512*a.val+64*b.val+i.val
    n < {horizon} → envelope n := by decide +kernel

theorem valid (n : ℕ) (hl : 64 ≤ n) (hu : n < {horizon}) :
    dyadicRow n (sumRep (support : Set ℕ) n) := by
  have hr : row n = sumRep (support : Set ℕ) n := by
    have h := packed_square_bits support {width} n room
    rw [square_exact] at h
    exact h
  let a : Fin {pages} := ⟨(n-64)/512,by omega⟩
  let b : Fin 8 := ⟨((n-64)%512)/64,by omega⟩
  let i : Fin 64 := ⟨(n-64)%64,by omega⟩
  have he : 64+512*a.val+64*b.val+i.val=n := by dsimp [a,b,i]; omega
  have h : 64+512*a.val+64*b.val+i.val < {horizon} →
      envelope (64+512*a.val+64*b.val+i.val) := all_blocks a b i
  rw [he] at h
  rw [← hr]
  simpa only [envelope,dyadicRow,Nat.log2_eq_log_two] using h hu

end Erdos66Certificates.Witness{horizon}

#print axioms Erdos66Certificates.Witness{horizon}.valid''')
