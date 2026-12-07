"""Emit a Lean proof DAG and exhaustive prime-root cover for a contiguous part of the certified strip."""
import argparse
import gzip
import hashlib
import json
import math
from collections import defaultdict
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("output", type=Path)
parser.add_argument("--start", type=int)
parser.add_argument("--adjacent", action="store_true", help="cover strict preceding-square witnesses starting at root 23")
parser.add_argument("--data-dir", type=Path, help="directory holding index-pairs.txt and lucas-certificates.txt.gz")
parser.add_argument("--stop", type=int, default=2000001)
parser.add_argument("--nodes-per-file", type=int, default=512)
parser.add_argument("--rows-per-block", type=int, default=128)
parser.add_argument("--blocks-per-file", type=int, default=32)
args = parser.parse_args()
base = 23 if args.adjacent else 1732051
args.start = base if args.start is None else args.start
prefix = "SquareAdjacentStrip" if args.adjacent else "SquareStrip"
section = "AdjacentData" if args.adjacent else "LucasData"
goal = "AdjacentRepresented" if args.adjacent else "Represented"
rowcheck = "adjacentBlockCheck" if args.adjacent else "blockCheck"
sound = "adjacentBlock_sound" if args.adjacent else "block_sound"
assert base <= args.start < args.stop <= 2000001
assert min(args.nodes_per_file, args.rows_per_block, args.blocks_per_file) > 0
out = args.output
out.mkdir(parents=True, exist_ok=True)
assert not list(out.glob(prefix+"*.lean")), "Choose an empty output directory"
data = args.data_dir or Path(__file__).resolve().parent.parent
if not (data / "index-pairs.txt").is_file():
    data = data / "pointwise-square-plus-two"
if args.adjacent and (data / "adjacent-window").is_dir():
    data = data / "adjacent-window"
alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
pairs = "".join((data / "index-pairs.txt").read_text().split())
fib = [0, 1]
while len(fib) < 64:
    fib.append(fib[-1] + fib[-2])
spf = [0] * args.stop
for q in range(2, math.isqrt(args.stop - 1) + 1):
    if not spf[q]:
        for n in range(q * q, args.stop, q):
            if not spf[n]:
                spf[n] = q
nodes = {}
with gzip.open(data / "lucas-certificates.txt.gz", "rt") as certs:
    for line in certs:
        n, g, *factors = map(int, line.split())
        nodes[n] = (g, factors)

def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"

def tuple_term(names):
    if not names:
        return "trivial"
    if len(names) == 1:
        return names[0]
    return "⟨" + ", ".join(names) + "⟩"

def chunks(seq, size):
    for j in range(0, len(seq), size):
        yield seq[j:j + size]

depths = {}
def include(n):
    if n not in depths:
        if n in nodes:
            depths[n] = 1 + max(map(include, nodes[n][1]))
        else:
            assert 2 <= n <= 97 and all(n % d for d in range(2, math.isqrt(n) + 1))
            depths[n] = 0
    return depths[n]

rows = []
composite_rows = {}
rank = sum(not spf[m] for m in range(base, args.start))
for m in range(args.start, args.stop):
    if spf[m]:
        d = spf[m]
        if d not in composite_rows:
            composite_rows[d] = (f".composite {d}", None)
        rows.append(composite_rows[d])
        continue
    i, j = [alphabet.index(c) for c in pairs[2 * rank : 2 * rank + 2]]
    rank += 1
    p = m * m + 2 - fib[i] - fib[j] ** 2
    assert p in nodes and i > 1 and j > 1 and p % 2 and (fib[i] % 2 or fib[j] % 2)
    if args.adjacent:
        assert (m-1)**2 < p < m*m and fib[i]%2 and fib[j]%2
    include(p)
    rows.append((f".witness {p} {i} {j}", p))
assert len(rows) == args.stop - args.start
del spf, pairs

module_of = {}
layers = defaultdict(list)
for n in sorted(depths):
    layers[depths[n]].append(n)
manifest = {}
order = []

def save(name, imports, body):
    imports = sorted(set(imports)) or ["SquareCertificate"]
    text = "\n".join(["import " + mod for mod in imports] +
        ["", "namespace SunA154258.SquareCertificate", "namespace " + section, "",
         "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000", ""] +
        body + ["", "end " + section, "end SunA154258.SquareCertificate", ""])
    raw = text.encode()
    (out / (name + ".lean")).write_bytes(raw)
    manifest[name] = {"imports": imports, "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
    order.append(name)

for depth in sorted(layers):
    for j, primes in enumerate(chunks(layers[depth], args.nodes_per_file)):
        name = f"{prefix}PrimesD{depth:02}S{j:03}"
        imports = set()
        body = []
        for p in primes:
            module_of[p] = name
            body.append(f"theorem p{p} : Nat.Prime {p} :=")
            if p in nodes:
                g, factors = nodes[p]
                imports.update(module_of[q] for q in factors)
                body.extend([f"  certified {p} {g} {p.bit_length()} {lean_list(factors)}",
                    f"    {tuple_term([f'p{q}' for q in factors])} (by decide +kernel)", ""])
            else:
                body.extend(["  by decide +kernel", ""])
        save(name, imports, body)

def combine(dst, name, ranges):
    lo, hi = ranges[0][0], ranges[-1][1]
    dst.extend([f"theorem {name} (m : ℕ) (low : {lo} ≤ m) (high : m < {hi})",
        f"    (prime : m.Prime) : {goal} m := by"])
    def visit(rr, level, lower, upper):
        indent = "  " * level
        if len(rr) == 1:
            dst.append(f"{indent}exact {rr[0][2]} m {lower} {upper} prime")
            return
        mid = len(rr) // 2
        pivot = rr[mid][0]
        h = f"h{pivot}"
        dst.append(f"{indent}by_cases {h} : m < {pivot}")
        dst.append(f"{indent}·")
        visit(rr[:mid], level + 1, lower, h)
        dst.append(f"{indent}·")
        visit(rr[mid:], level + 1, f"(Nat.le_of_not_gt {h})", upper)
    visit(ranges, 1, "low", "high")
    dst.append("")

blocks = []
lo = args.start
for block in chunks(rows, args.rows_per_block):
    blocks.append((lo, lo + len(block), block))
    lo += len(block)
groups = []
for j, group in enumerate(chunks(blocks, args.blocks_per_file)):
    name = f"{prefix}Roots{j:03}"
    body, parts, imports = [], [], ({"AdjacentCertificate"} if args.adjacent else set())
    for lo, hi, block in group:
        primes = [p for _, p in block if p is not None]
        imports.update(module_of[p] for p in primes)
        body.extend([f"private def known{lo} : List ℕ := {lean_list(primes)}",
            f"private theorem primes{lo} : known{lo}.Forall Nat.Prime :=",
            "  " + tuple_term([f"p{p}" for p in primes]), "",
            f"private def rows{lo} : List Row :="])
        texts = [s for s, _ in block]
        for k in range(0, len(texts), 5):
            body.append(("  [" if k == 0 else "   ") + ", ".join(texts[k:k + 5]) +
                        ("]" if k + 5 >= len(texts) else ","))
        body.extend(["",f"private theorem checked{lo} : {rowcheck} known{lo} {lo} rows{lo} = true := by decide +kernel",
            f"private theorem block{lo} (m : ℕ) (low : {lo} ≤ m) (high : m < {hi})",
            f"    (prime : m.Prime) : {goal} m :=",
            f"  {sound} known{lo} primes{lo} {lo} rows{lo} checked{lo} m low high prime",""])
        parts.append((lo, hi, f"block{lo}"))
    lo, hi = parts[0][0], parts[-1][1]
    combine(body, f"group{lo}", parts)
    save(name, imports, body)
    groups.append((lo, hi, f"group{lo}", name))
body = []
combine(body, "all_represented", [g[:3] for g in groups])
body.append("#print axioms all_represented")
save(prefix, [g[3] for g in groups], body)
receipt = dict(start=args.start, stop=args.stop, root_count=sum(p is not None for _, p in rows),
               lucas_nodes=len(depths), prime_layers={str(k): len(v) for k,v in sorted(layers.items())},
               nodes_per_file=args.nodes_per_file, rows_per_block=args.rows_per_block,
               blocks_per_file=args.blocks_per_file, order=order, modules=manifest)
if args.adjacent:
    receipt.update(target=prefix, adjacent=True)
(out / "manifest.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
print(f"{len(rows)} roots, {receipt['root_count']} prime roots, {len(depths)} total prime nodes, "
      f"{len(order)} Lean modules, {sum(v['bytes'] for v in manifest.values())} source bytes")
