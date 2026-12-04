"""Verify the persisted physical key inventory and its native checker receipts.

Run from the session root using python3 -I research592/source-scout/six-cut-inventory/verify.py.
This reads all Lean sources and checker receipts without rebuilding any module.
"""
import ast
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import re

OUT = Path(__file__).resolve().parent
SRC = Path("lean-verifier/scratch-modules")
RESULTS = Path("lean-verifier/results")
BATCH = "W19FiveCutBatch"
PART = "W19FiveCutPart"
TABLE = "W19FiveCutLookup"
EARLY = ["W19TwoLeafWords", "W19ThreeLeafWords", "W19FourLeafWords"]
PINS = {
    "compiler": "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source(name):
    return (SRC / (name + ".lean")).read_text()


def verify_native(name):
    """Match contemporaneous source/audit receipts to current sources, logs and pins."""
    checked = {}
    for module in [name, name + "Audit"]:
        path = RESULTS / module / "receipt.json"
        receipt = json.loads(path.read_text())
        assert all(receipt[k] == v for k, v in PINS.items()), module
        assert receipt["exit_status"] == 0 and receipt["source_unchanged"], module
        assert receipt["source_sha256"] == digest((SRC / (module + ".lean")).read_bytes()), module
        assert receipt["command"] == ["lean", "-j1", "-R", ".", "-o", "out/" + module + ".olean", module + ".lean"]
        assert receipt["module"] == module and receipt["stderr"] == ""
        assert receipt["stdout"] == (RESULTS / module / "compile.log").read_text()
        if module == name:
            assert receipt["stdout"] == ""
        else:
            declarations = re.findall(r"^#print axioms (\S+)", source(module), re.M)
            reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", receipt["stdout"])
            assert declarations and [r[0] for r in reports] == declarations, module
            assert set.union(set(), *({x.strip() for x in ax.split(",") if x.strip()} for _, ax in reports)) <= {"propext", "Classical.choice", "Quot.sound"}
        checked[module] = {
            "source_sha256": receipt["source_sha256"], "receipt_sha256": digest(path.read_bytes()),
            "completed_utc": receipt["finished_at_utc"], "receipt": str(path),
        }
    return checked


def table(gaps):
    t = [[1]]
    for g in gaps:
        if g == 1:
            t[-1][-1] += 1
        elif g == 2:
            t[-1].append(1)
        else:
            assert g == 3
            t.append([1])
    return t


def encode(t):
    ds = [len(t)]
    for group in t:
        ds.extend([len(group) - 1, *(n - 1 for n in group)])
    return tuple(ds)


def entries(module):
    """Resolve the concrete public entries, including joined proof-carrying chunks."""
    src = source(module)
    definitions = {}
    for name, digits, left, right in re.findall(r"private def ((?:profile|case)([123]+)) : (?:Entry|Raw) :=\s*\((\[[\d, ]+\]),(\[[\d, ]+\]),", src):
        assert name not in definitions
        definitions[name] = (digits, tuple(ast.literal_eval(left)), tuple(ast.literal_eval(right)))
    sequence = re.search(r"^def entries : List (?:Entry|Raw) := \[([^\]]+)\]", src, re.M)
    if sequence:
        actual = sequence[1].split(",")
    else:
        groups = dict(re.findall(r"private def (group\d+) : (?:Chunk|Part) 9 :=\s*⟨\[([^\]]+)\],rfl,rfl⟩", src))
        assembly = re.search(r"private def (?:allEntries|allProfiles) : (?:Part|Chunk) 243 := ([^\n]+)", src)
        assert assembly and len(groups) == 27 and re.search(r"def entries .* := (allEntries.entries|allProfiles.items)", src)
        assert re.search(r"private def join .*?\n\s*(?:by\s*)?⟨\w+\.(?:items|entries)\s*\+\+\s*\w+\.(?:items|entries)", src)
        actual = [name for chunk in re.findall(r"group\d+", assembly[1]) for name in groups[chunk].split(",")]
    assert len(actual) == len(set(actual)) == len(definitions) and set(actual) == set(definitions)
    return [definitions[name] for name in actual]


def width(c):
    return [()] if c == 0 else list(itertools.product((1, 2, 3), repeat=c-1))


lookup = source(TABLE)
inside = source("W19InsideCover")
balance = source("W19ActualCutBalance")
assert "l=[1,0,0] ∧ r=[0]" in inside and "theorem zeroPair_solved" in inside
assert "theorem insideZero" in balance and "t.rightEvents.count .cut=0" in balance
assert "zeroPair z ∨ ∃ e ∈ W19FiveCutLookup.entries" in source("W19InsideSixCuts")
assert "W19SmallTableLookup.allEntries++raw.map liftEntry" in lookup
zero = (encode([[1]]), encode([]))
assert zero == ((1, 0, 0), (0,))
seen = {zero}
records = ["left_cuts\tright_cuts\tprofile_gaps\tleft_physical_digits\tright_physical_digits\tsource\trow"]
records.append("1\t0\t-\t1,0,0\t0\tW19InsideCover.zeroPair_solved\t-")
strata = [{"left": 1, "right": 0, "ordered_left_tables": 1, "ordered_right_tables": 1, "distinct": 1}]
batches = []
early = {}
for c in range(2, 6):
    modules = [EARLY[c - 2]] if c < 5 else [BATCH + str(i) for i in range(9)]
    canonical = list(itertools.product(width(c), width(c - 1)))
    actual = []
    for i, mod in enumerate(modules):
        rows = entries(mod)
        native = verify_native(mod)
        if c == 5:
            assert len(rows) == 243
            part = PART + str(i)
            assert f"| {i} => {mod}.entries" in lookup and f"| {i} => {part}.rows" in lookup
            prows = ast.literal_eval(re.search(r"def rows : List Table := (.+)", source(part))[1])
            assert prows == [table(x) for x in width(5)[9 * i:9 * (i + 1)]]
            assert (RESULTS / (mod + "Audit") / "compile.log").read_text().splitlines() == [
                f"'{mod}.checked' depends on axioms: [propext]", f"'{mod}.size' depends on axioms: [propext]"]
            batches.append({"batch": i, "global_ternary_indices": [i * 243, (i + 1) * 243 - 1],
                            "rows": len(rows), "left_tables": len(prows), "right_tables_per_left": 27,
                            "records_native": native, "lookup_native": verify_native(part)})
        else:
            early[mod] = native
        actual.extend((mod, ix, labels, left, right) for ix, (labels, left, right) in enumerate(rows))
    assert len(actual) == len(canonical)
    for (mod, local, labels, left, right), (gl, gr) in zip(actual, canonical):
        assert labels == "".join(map(str, gl + gr))
        assert (left, right) == (encode(table(gl)), encode(table(gr)))
        assert (left, right) not in seen
        seen.add((left, right))
        records.append(f"{c}\t{c-1}\t{labels}\t{','.join(map(str,left))}\t{','.join(map(str,right))}\t{mod}\t{local}")
    strata.append({"left": c, "right": c-1, "ordered_left_tables": len(width(c)),
                   "ordered_right_tables": len(width(c-1)), "distinct": len(canonical)})
assert len(seen) == 2461 and len(seen) - 1 == 2460 and sum(v["distinct"] for v in strata[:-1]) == 274
chain = {m: verify_native(m) for m in ["W19InsideCover", "W19ActualCutBalance", "W19SmallTableLookup",
    "W19FiveCutIndex", TABLE, "W19InsideSixCuts", "W19SixCutGraphWitness", "W19BuilderCaseComplete", "W19SixCutCountergraph"]}
payload = ("\n".join(records) + "\n").encode()
(OUT / "physical-keys.tsv.gz").write_bytes(gzip.compress(payload, mtime=0))
report = {
    "result": "PASS", "native_receipt_audit": "Persisted compiler runs re-bound to the current source and full output; no new Lean rebuild.",
    "target": "W19SixCutCountergraph.failure_iff", "pins": PINS, "strata": strata,
    "distinct_table_pairs": len(seen), "distinct_nonzero_right_explicit_certificates": len(seen) - 1,
    "prior_274": "1 zero-right case + 3 two/one + 27 three/two + 243 four/three",
    "five_four": "9 batches of 243 = 81 left tables times 27 right tables = 2187",
    "key_model": "For positive c leaves, each adjacent-leaf gap is 1, 2, or 3; this gives 3^(c-1) tables. For zero leaves the lone table [] encodes [0]. The integer lookup key is local to a cut-count stratum.",
    "zero": {"left_table": [[1]], "right_table": [], "left_record": list(zero[0]), "right_record": list(zero[1]),
             "proof": "W19InsideCover.zeroPair_solved; W19ActualCutBalance.insideZero"},
    "reservoir_scope": "One normalization e works for all infinite H and all floors. The winning strictly increasing f has range in H. The trace has increasing physical Builder labels above the floor; its type states no H-membership for those labels.",
    "logical_scope": "The iff includes triangle-freeness and absence of a full-rank independent set. It is a necessary large-trace obstruction and an equivalent counterexample characterization. No countergraph existence or Ramsey resolution follows.",
    "inventory_tsv_sha256_uncompressed": digest(payload), "batches": batches, "earlier_native": early, "dependent_native": chain,
}
(OUT / "report.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": "PASS", "unique": len(seen), "strata": [v["distinct"] for v in strata],
                  "batches":len(batches), "keys_sha256":digest(payload)}, indent=2))
