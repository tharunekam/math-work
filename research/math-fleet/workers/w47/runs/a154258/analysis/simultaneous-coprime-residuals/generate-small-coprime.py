"""Supply explicit finite rows below the two infinite residue-cover thresholds."""

from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import sys


spec = spec_from_file_location("catalog", Path(__file__).with_name("generate-residue-instances.py"))
catalog = module_from_spec(spec)
spec.loader.exec_module(catalog)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def find_row(n, k, shifts):
    candidates = [h for h in shifts if h <= n - 3 and (n - h) % 2 == 1]
    candidates.sort(key=lambda h: (not is_prime(n - h), h))

    def grow(row, remaining):
        if len(row) == k:
            return sorted(row)
        for index, h in enumerate(remaining):
            if len(row) + len(remaining) - index < k:
                break
            compatible = [m for m in remaining[index + 1:] if gcd(n - h, n - m) == 1]
            success = grow(row + [h], compatible)
            if success is not None:
                return success
        return None

    return grow([], candidates)


def emit(k, lo, limit, output):
    hi = limit + 3
    shifts = catalog.shifts_by_value(limit)
    values = sorted(shifts)
    ids = {h: i for i, h in enumerate(values)}
    rows = []
    for n in range(lo, hi):
        row = find_row(n, k, values)
        assert row and len(set(row)) == k
        assert all(gcd(n - a, n - b) == 1 for a, b in combinations(row, 2))
        rows.append(catalog.array(str(ids[h]) for h in row).replace("\n", "").replace(" ", ""))
    assert find_row(lo - 1, k, values) is None
    data = catalog.array(f"({h},{s},{t})" for h, s, t in map(shifts.__getitem__, values))
    proofs, result = catalog.range_certificate("rows", "valid", hi - lo, 8)
    output.write_text(f"""import DirectCoprimeRows
import CheckedRanges

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.Small{k}
open A154258.ResidueCertificate

def entries : Array CandidateStamp := {data}
def rows : Array (Array Nat) := {catalog.array(rows)}
def stamp (j : Nat) (i : Fin {k}) : CandidateStamp := entries[(rows[j]!)[i.val]!]!
def valid (j : Nat) : Bool := decide (DirectFacts {k} {limit} ({lo}+j) (stamp j))
{proofs}
theorem conclusion (n : Nat) (small : {lo}≤n) (large : n<{hi}) :
    CandidateConclusion {k} {limit} n := by
  have checked := {result} (n-{lo}) (Nat.zero_le _) (by omega)
  have facts : DirectFacts {k} {limit} ({lo}+(n-{lo})) (stamp (n-{lo})) :=
    of_decide_eq_true checked
  have rep : {lo}+(n-{lo})=n := by omega
  rw [rep] at facts
  exact conclusion_of_direct _ facts

#print axioms conclusion
end A154258.ResidueCertificate.Small{k}
""", encoding="utf-8")


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for k, lo, limit in [(7, 69, 1211), (8, 92, 2038)]:
        emit(k, lo, limit, out / f"Small{k}.lean")
