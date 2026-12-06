"""Verify the published lower witnesses, reconstruct their Lean sources, and optionally replay the original CRT inputs."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re


def primes_through(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def compare_source(remainders, rows):
    pattern = re.compile(
        r"^n=(\d+), p_n=(\d+), omega\(n\)=(\d+), n_seq=\d+\s*\n"
        r"primes\s+([\d ]+)\n\s*1\s+\d+\s+\*\s+([\d ]+)$", re.M
    )
    groups = {}
    for match in pattern.finditer(remainders.read_text(encoding="utf-8", errors="replace")):
        index, cutoff, omega = map(int, match.group(1, 2, 3))
        odd = list(map(int, match[4].split()))
        residues = list(map(int, match[5].split()))
        if len(odd) != len(residues) or 1 + len(odd) != index:
            raise ValueError("incomplete author data for index " + str(index))
        shift, period = 1, 2
        for p, r in zip(odd, residues):
            shift += period * ((2 * r - shift) * pow(period, -1, p) % p)
            period *= p
        groups[index] = (cutoff, 2 * omega + 1, shift)
    for row in rows:
        if groups[row["prime_index"]] != (row["cutoff"], row["length"], int(row["shift"])):
            raise ValueError("published remainder reconstruction differs")


def build_row(row):
    cutoff, length, shift = row["cutoff"], row["length"], int(row["shift"])
    primes = primes_through(cutoff)
    period = prod(primes)
    if len(primes) != row["prime_index"] or primes[-1] != cutoff or not 0 <= shift < period:
        raise ValueError("inconsistent primorial or CRT representative")
    first = (-shift) % period
    last = first + length + 1
    if gcd(first, period) != 1 or gcd(last, period) != 1:
        raise ValueError("a proposed endpoint is not a unit")
    divisors = [0]
    for n in range(1, length + 1):
        hits = [p for p in primes if n % p == shift % p]
        if not hits or gcd(first + n, period) <= 1:
            raise ValueError(f"uncovered site {n} at cutoff {cutoff}")
        divisors.append(min(hits))
    return period, first, last, divisors


def source(row, period, first, divisors):
    cutoff, length, shift = row["cutoff"], row["length"], row["shift"]
    witnesses = ", ".join(map(str, divisors))
    return f"""import PublishedLower

/-! Certified Ziller–Morack lower witness at prime cutoff {cutoff}. -/

namespace Fleet687.PublishedLower.Cutoff{cutoff}

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def divisors : Array ℕ := #[{witnesses}]

private def divisor (n : ℕ) : ℕ := divisors[n]?.getD 0

theorem cover : Green46.IsCoveredByResidues {cutoff} {length} := by
  have checked : ∀ n ∈ List.range {length + 1}, 1 ≤ n →
      divisor n ≤ {cutoff} ∧ (divisor n).Prime ∧ n ≡ {shift} [MOD divisor n] := by
    decide +kernel
  refine ⟨fun _ => {shift}, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨bound, prime, hit⟩ := checked n (List.mem_range.mpr (by omega)) lo
  exact ⟨divisor n, bound, prime, hit⟩

theorem lower {{x : ℕ}} (hx : {cutoff} ≤ x) : {length} ≤ Erdos687.Y x :=
  lower_of_cover hx cover

theorem period_eq_primorial : {period} = primorial {cutoff} := by decide +kernel

theorem consecutive_units :
    Nat.gcd {first} {period} = 1 ∧ Nat.gcd ({first} + {length + 1}) {period} = 1 ∧
    ∀ n : ℕ, {first} < n → n < {first} + {length + 1} → 1 < Nat.gcd n {period} := by
  have interior : ∀ i ∈ List.range {length}, 1 < Nat.gcd ({first} + (i + 1)) {period} := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n lo hi
  let i := n - {first} - 1
  have bounded : i < {length} := by dsimp [i]; omega
  have position : {first} + (i + 1) = n := by dsimp [i]; omega
  simpa only [position] using interior i (List.mem_range.mpr bounded)

#print axioms cover
#print axioms lower
#print axioms period_eq_primorial
#print axioms consecutive_units

end Fleet687.PublishedLower.Cutoff{cutoff}
"""


def write(path, content):
    path.write_text(content, encoding="utf-8", newline="\n")


def main():
    parser = ArgumentParser()
    parser.add_argument("destination", type=Path)
    parser.add_argument("--remainders", type=Path)
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    rows = json.loads((base / "witnesses.json").read_bytes())["witnesses"]
    if [row["prime_index"] for row in rows] != list(range(26, 55)):
        raise ValueError("prime-index range changed")
    if args.remainders:
        compare_source(args.remainders, rows)
    out = args.destination
    out.mkdir(parents=True, exist_ok=True)
    modules = ["PublishedLower"]
    audit = {modules[0]: ["Fleet687.PublishedLower.lower_of_cover"]}
    write(out / "PublishedLower.lean", (base / "PublishedLower.lean").read_text(encoding="utf-8"))
    facts = []
    for row in rows:
        period, first, last, divisors = build_row(row)
        cutoff = row["cutoff"]
        module = "Published" + str(cutoff)
        modules.append(module)
        body = source(row, period, first, divisors)
        write(out / (module + ".lean"), body)
        qualified = "Fleet687.PublishedLower.Cutoff" + str(cutoff) + "."
        audit[module] = [qualified + name for name in ("cover", "lower", "period_eq_primorial", "consecutive_units")]
        facts.append({
            "cutoff": cutoff, "covered_length": row["length"], "first_unit": str(first),
            "last_unit": str(last), "primorial": str(period), "sha256": sha256(body.encode()).hexdigest(),
        })
    write(out / "modules.txt", "\n".join(modules) + "\n")
    write(out / "audit.json", json.dumps(audit, indent=2) + "\n")
    write(out / "integer-replay.json", json.dumps(facts, indent=2) + "\n")


if __name__ == "__main__":
    main()
