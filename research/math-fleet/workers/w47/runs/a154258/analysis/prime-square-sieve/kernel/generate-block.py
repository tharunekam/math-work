"""Generate a fully kernel-checkable prime-root interval from the durable Lucas certificates."""
import argparse
import gzip
import math
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("start", type=int)
parser.add_argument("stop", type=int, help="exclusive upper root")
parser.add_argument("output", type=Path)
args = parser.parse_args()
data = Path(__file__).resolve().parent.parent
base = 1732051
assert base <= args.start < args.stop <= 2000001
alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
pairs = "".join((data / "index-pairs.txt").read_text().split())
fib = [0, 1]
for _ in range(62):
    fib.append(fib[-2] + fib[-1])
spf = [0] * args.stop
for q in range(2, math.isqrt(args.stop - 1) + 1):
    if spf[q] != 0:
        continue
    for mult in range(q * q, args.stop, q):
        if spf[mult] == 0:
            spf[mult] = q
nodes = {}
with gzip.open(data / "lucas-certificates.txt.gz", "rt") as stream:
    for line in stream:
        p, g, *factors = map(int, line.split())
        nodes[p] = (g, factors)
rows = []
wanted = set()
residuals = []
offset = sum(spf[n] == 0 for n in range(base, args.start))
for m in range(args.start, args.stop):
    if spf[m] != 0:
        rows.append(f".composite {spf[m]}")
        continue
    i, j = [alphabet.index(c) for c in pairs[2 * offset:2 * offset + 2]]
    offset += 1
    p = m * m + 2 - fib[i] - fib[j] ** 2
    assert p in nodes and p % 2 == 1 and (fib[i] % 2 or fib[j] % 2)
    residuals.append(p)
    rows.append(f".witness {p} {i} {j}")

def add(p):
    if p in wanted:
        return
    wanted.add(p)
    if p in nodes:
        for q in nodes[p][1]:
            add(q)
    else:
        assert 1 < p <= 97 and not any(p % d == 0 for d in range(2, math.isqrt(p) + 1))
for p in residuals:
    add(p)

def tuple_term(names):
    if not names:
        return "trivial"
    if len(names) == 1:
        return names[0]
    return "⟨" + ", ".join(names) + "⟩"

def lean_list(items):
    return "[" + ", ".join(map(str, items)) + "]"

buffer = ["import SquareCertificate", "", "namespace SunA154258.SquareCertificate",
          f"namespace Range{args.start}To{args.stop}", "",
          "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000", ""]
for p in sorted(wanted):
    buffer.append(f"private theorem p{p} : Nat.Prime {p} :=")
    if p in nodes:
        g, factors = nodes[p]
        buffer.append(f"  certified {p} {g} {p.bit_length()} {lean_list(factors)}")
        buffer.append(f"    {tuple_term([f'p{q}' for q in factors])} (by decide +kernel)")
    else:
        buffer.append("  by decide +kernel")
    buffer.append("")
buffer.extend(["private def known : List ℕ :=", "  " + lean_list(residuals), "",
               "private theorem known_primes : known.Forall Nat.Prime :=",
               "  " + tuple_term([f"p{p}" for p in residuals]), "",
               "private def rows : List Row :="])
for k in range(0, len(rows), 5):
    block = ", ".join(rows[k:k+5])
    prefix = "  [" if k == 0 else "   "
    suffix = "]" if k + 5 >= len(rows) else ","
    buffer.append(prefix + block + suffix)
buffer.extend(["",f"private theorem checked : blockCheck known {args.start} rows = true := by decide +kernel","",
               "/-- Every prime root in this interval has an explicit genuine odd-prime Fibonacci witness. -/",
               f"theorem all_represented (m : ℕ) (lo : {args.start} ≤ m) (hi : m < {args.stop})",
               "    (prime : m.Prime) : Represented m :=",
               f"  block_sound known known_primes {args.start} rows checked m lo hi prime","",
               "#print axioms all_represented",f"end Range{args.start}To{args.stop}",
               "end SunA154258.SquareCertificate",""])
args.output.write_text("\n".join(buffer))
print(f"interval [{args.start}, {args.stop}), {len(residuals)} prime roots, {len(wanted)} prime nodes, {args.output.stat().st_size} bytes")
