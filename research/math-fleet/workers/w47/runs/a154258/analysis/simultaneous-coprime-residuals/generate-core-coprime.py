"""Generate low-memory, kernel-checked arithmetic instances for the two catalogues."""

import importlib.util
import json
import sys
from pathlib import Path


def import_script(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


catalog = import_script("generate-residue-instances")
small = import_script("generate-small-coprime")


def module(out, unit, deps, namespace, body):
    text = "module\n\nprelude\n" + "".join("public import " + dep + "\n" for dep in deps)
    text += """@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
"""
    text += f"namespace {namespace}\nopen A154258.ResidueCertificate A154258.ResidueCertificate.Core\n"
    (out / (unit + ".lean")).write_text(text + body + "\nend " + namespace + "\n")
    return unit


def packed(values, bits):
    return sum(x << (i * bits) for i, x in enumerate(values))


def table(rows, shifts, k):
    unique = sorted(set().union(*map(set, rows)))
    pos = {h: j for j, h in enumerate(unique)}
    bits = max(1, (len(unique) - 1).bit_length())
    rbits = k * bits
    ordered = [packed([pos[h] for h in row], bits) for row in rows]
    words = [hex(packed(ordered[j:j + 12], rbits)) for j in range(0, len(rows), 12)]
    # Each admissible shift has two indices below 32 at the present certified cutoffs.
    assert all(max(shifts[h][1:]) < 32 for h in unique)
    enc = [hex(h * 1024 + shifts[h][1] * 32 + shifts[h][2]) for h in unique]
    return f"""
def codes : Array Nat := {catalog.array(words)}
def encodedEntries : Array Nat := {catalog.array(enc)}
def getStamp (j : Nat) (i : Fin {k}) : CandidateStamp :=
  let row := codes[j / 12]! >>> ((j % 12) * {rbits})
  let h := (row >>> (i.val * {bits})) % (2^{bits})
  let word := encodedEntries[h]!
  (word >>> 10, (word >>> 5) % 32, word % 32)
"""


def emit(k, parity, graph, out):
    name = f"Catalog{k}Parity{parity}"
    parent = "A154258.ResidueCertificate." + name
    namespace = parent + ".Arithmetic"
    prefix = "Core" + name
    rows = graph["rows"]
    limit = max(map(max, rows))
    n = len(rows)
    data = table(rows, catalog.shifts_by_value(limit), k)
    data += f"""
def stamp (j : Fin {n}) (i : Fin {k}) : CandidateStamp := getStamp j.val i
def validRow (i : Nat) : Bool :=
  decide (RowFacts {k} {parity} {limit} (stamp (rowId i)) (conflicts (rowId i)))
"""
    units = [module(out, prefix + "Data", ["CoreCandidateCatalog", "CheckedRanges",
                    name + ("Index" if len(graph["states"]) > 512 else "Graph"),
                    "Init.Data.Nat.Bitwise.Basic"], namespace, data)]
    segments = []
    for lo in range(0, n, 4):
        hi = min(n, lo+4)
        symbol = f"rows_{lo}_{hi}"
        body = f"""
theorem {symbol} : CheckedRange (fun i => validRow i = true) {lo} {hi} :=
  checkedRange_of_all validRow {lo} {hi-lo} (by decide +kernel)
"""
        units.append(module(out, f"{prefix}Rows{lo:03}", [units[0]], namespace, body))
        segments.append((lo, hi, symbol))
    merge, final = catalog.merge_ranges("total", "validRow", segments)
    root = graph["root"]
    body = merge + f"""
theorem conclusion (n : Nat) (size : {limit}+3≤n) (parityEq : n%2={parity}) :
    CandidateConclusion {k} {limit} n := by
  apply from_accepted_catalog rowId stamp conflicts node {root} allNodes rootEmpty _ size parityEq
  intro j
  have cert := {final} j.val (Nat.zero_le _) j.isLt
  have h : RowFacts {k} {parity} {limit} (stamp (rowId j.val)) (conflicts (rowId j.val)) := of_decide_eq_true cert
  have same : rowId j.val = j := Fin.eq_of_val_eq (Nat.mod_eq_of_lt j.isLt)
  simpa only [same] using h
#print axioms conclusion
"""
    units.append(module(out, prefix, [name + "Graph"] + units[1:], namespace, body))
    return units


def emit_small(k, lo, limit, out):
    hi = limit + 3
    shifts = catalog.shifts_by_value(limit)
    values = sorted(shifts)
    rows = [small.find_row(n, k, values) for n in range(lo, hi)]
    assert all(rows) and small.find_row(lo-1, k, values) is None
    ns = f"A154258.ResidueCertificate.Core.Small{k}"
    prefix = f"CoreSmall{k}"
    data = table(rows, shifts, k) + f"""
def validRow (j : Nat) : Bool := decide (DirectFacts {k} {limit} ({lo}+j) (getStamp j))
"""
    units = [module(out, prefix + "Data", ["CoreDirectCoprimeRows", "CheckedRanges",
                    "Init.Data.Nat.Bitwise.Basic"], ns, data)]
    segments = []
    for start in range(0, hi-lo, 16):
        stop = min(hi-lo, start+16)
        proofs, last = catalog.range_certificate("direct", "validRow", stop-start, 4, start)
        units.append(module(out, f"{prefix}Rows{start:04}", [units[0]], ns, proofs))
        segments.append((start, stop, last))
    merge, final = catalog.merge_ranges("span", "validRow", segments)
    body = merge + f"""
theorem conclusion (n : Nat) (small : {lo}≤n) (large : n<{hi}) :
    CandidateConclusion {k} {limit} n := by
  have checked := {final} (n-{lo}) (Nat.zero_le _) (by omega)
  have h : DirectFacts {k} {limit} ({lo}+(n-{lo})) (getStamp (n-{lo})) := of_decide_eq_true checked
  have rep : {lo}+(n-{lo})=n := by omega
  rw [rep] at h
  exact conclusion_of_direct _ h
#print axioms conclusion
"""
    units.append(module(out, prefix, units[1:], ns, body))
    return units

if __name__ == "__main__":
    certificates, out = map(Path, sys.argv[1:])
    for key, graph in json.loads(certificates.read_text()).items():
        k, parity = map(int, key.split("-"))
        units = emit(k, parity, graph, out)
        (out / f"core-{k}-{parity}-order.txt").write_text("\n".join(units)+"\n")
    for k, low, bound in [(7, 69, 1211), (8, 92, 2038)]:
        units = emit_small(k, low, bound, out)
        (out / f"core-small-{k}-order.txt").write_text("\n".join(units)+"\n")
