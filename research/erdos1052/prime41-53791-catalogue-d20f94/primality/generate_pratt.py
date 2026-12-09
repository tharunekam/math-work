#!/usr/bin/env python3
"""Generate and verify the 305-prime catalogue witness using Lucas certificates."""
import argparse
from functools import cache
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path

GROUP_SIZE = 16
TRIAL_LIMIT = 16384

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("realization", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
raw = args.realization.read_bytes()
data = json.loads(raw)
targets = data["baseline"] + [row[0] for row in data["rows"]]
assert targets == sorted(set(targets)) and len(targets) == 305
limit = isqrt(max(targets))
flags = bytearray(b"\1") * (limit + 1)
flags[:2] = b"\0\0"
for q in range(2, isqrt(limit) + 1):
    if flags[q]:
        flags[q*q::q] = bytes((limit-q*q)//q+1)
small = [q for q, flag in enumerate(flags) if flag]


@cache
def node(p):
    rest = p - 1
    factors = []
    for q in small:
        if q*q > rest:
            break
        power = 0
        while rest % q == 0:
            power += 1
            rest //= q
        if power:
            factors.append((q, power))
    if rest > 1:
        factors.append((rest, 1))
    assert prod(q**e for q, e in factors) == p-1
    witness = next(a for a in range(1, p) if pow(a, p-1, p) == 1 and
                   all(pow(a, (p-1)//q, p) != 1 for q, _ in factors))
    return witness, factors


def group_nodes(group):
    needed = set(group)
    todo = list(group)
    while todo:
        for q, _ in node(todo.pop())[1]:
            if q > TRIAL_LIMIT and q not in needed:
                needed.add(q)
                todo.append(q)
    known = set()
    cert = []
    for p in sorted(needed):
        a, fs = node(p)
        for q, _ in fs:
            assert q in known or (q <= TRIAL_LIMIT and q in small)
        assert 2 <= p and prod(q**e for q, e in fs) == p-1 and pow(a, p-1, p) == 1
        assert all(pow(a, (p-1)//q, p) != 1 for q, _ in fs)
        known.add(p)
        cert.append((p, a, fs))
    return cert


def write(name, content):
    path = args.output / name
    if args.check:
        if path.read_bytes() != content.encode():
            raise ValueError("generated artifact differs: " + str(path))
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content.encode())


groups = [targets[i:i+GROUP_SIZE] for i in range(0, len(targets), GROUP_SIZE)]
all_nodes = set()
group_stats = []
header = ["import Repeated41TailPratt", "import Catalogue53791Exclusion",
          "import Support53791CatalogueCore", "",
          "namespace Erdos1052.Catalogue53791.Primality", "open Repeated41TailPratt",
          "set_option maxRecDepth 32768", "set_option maxHeartbeats 0", ""]
parts = header.copy()
parts += [
    "private theorem checked_targets {ns : List Node} {ts : List Nat}",
    "    (arith : nodesB [] ns = true)",
    "    (covered : ts.all (fun p => (ns.map Node.number).contains p) = true)",
    "    (lucas : Lucas) : Checked ts := by",
    "  have h := nodes_sound (known := []) lucas (by simp [Checked]) arith",
    "  rw [List.append_nil] at h",
    "  intro p hp",
    "  exact h p (List.contains_iff_mem.mp ((List.all_eq_true.mp covered) p hp))", "",
    "private theorem checked_append {a b : List Nat} (ha : Checked a) (hb : Checked b) :",
    "    Checked (a ++ b) := by", "  intro p hp",
    "  exact (List.mem_append.mp hp).elim (ha p) (hb p)", ""]
for i, group in enumerate(groups):
    cert = group_nodes(group)
    all_nodes.update(p for p, _, _ in cert)
    group_stats.append(len(cert))
    parts += [f"private def targets{i} : List Nat := {group}",
              f"private def nodes{i} : List Node := ["]
    for j, (p, a, factors) in enumerate(cert):
        fs = ", ".join(f"({q},{e})" for q,e in factors)
        parts.append(f"  ⟨{p}, {a}, [{fs}]⟩" + ("," if j+1 < len(cert) else "]"))
    parts += ["", f"private theorem checked{i} (lucas : Lucas) : Checked targets{i} :=",
              f"  checked_targets (ns := nodes{i}) (by decide +kernel) (by decide +kernel) lucas", ""]
ts = " ++ ".join(f"targets{i}" for i in range(len(groups)))
parts += ["theorem candidates_checked (lucas : Lucas) : Checked candidates := by",
          f"  have split : candidates = {ts} := by decide +kernel", "  rw [split]"]
tail = f"(checked{len(groups)-1} lucas)"
for j in reversed(range(len(groups)-1)):
    tail = f"(checked_append (checked{j} lucas) {tail})"
parts += ["  exact " + tail, "",
          "theorem candidates_noProperDivisor_of_lucas (lucas : Lucas) :",
          "    ∀ p ∈ candidates, Erdos1052.Support53791.Catalogue.NoProperDivisor p := by",
          "  intro p hp d hlt hgt hdp", "  rcases (candidates_checked lucas p hp).2 d hdp with h | h <;> omega", "",
          "#print axioms candidates_checked", "#print axioms candidates_noProperDivisor_of_lucas", "",
          "end Erdos1052.Catalogue53791.Primality", ""]
source = "\n".join(parts)
write("Catalogue53791Pratt.lean", source)
stock = """import Repeated41TailPrattRegistered
import Catalogue53791Pratt

namespace Erdos1052.Catalogue53791

theorem candidates_noProperDivisor :
    ∀ p ∈ candidates, Erdos1052.Support53791.Catalogue.NoProperDivisor p :=
  Primality.candidates_noProperDivisor_of_lucas Repeated41TailPrattRegistered.stock_lucas

#print axioms candidates_noProperDivisor

end Erdos1052.Catalogue53791
"""
write("Catalogue53791Primes.lean", stock)
metadata = {"realization_sha256":sha256(raw).hexdigest(), "targets":len(targets),
            "group_size":GROUP_SIZE, "group_nodes":group_stats,
            "distinct_certificate_nodes":len(all_nodes),"total_certificate_nodes":sum(group_stats),
            "small_input_trial_limit":TRIAL_LIMIT, "largest_prime":max(targets),
            "pratt_source_sha256":sha256(source.encode()).hexdigest(),
            "registered_source_sha256":sha256(stock.encode()).hexdigest()}
write("pratt-inputs.json",json.dumps(metadata,indent=2)+"\n")
print(json.dumps(metadata))
