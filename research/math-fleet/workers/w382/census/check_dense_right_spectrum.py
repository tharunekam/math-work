"""Check every attained right capacity and all exact 23+17 joins on the original board."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "boundary"))
from masked_partition_project import fold, prepare
from dense_scores import emit_scores

build, prior, lean = (Path(x).resolve() for x in sys.argv[1:4])
namespace = "Erdos142Interval90.DenseRightSpectrum.Checked"
stock, version, caps, _, _ = prepare(build, prior, lean, "DenseRightSpectrum", namespace)

def read_table(filename):
    return [tuple(map(int, line.split())) for line in (HERE / filename).read_bytes().splitlines()]

data = read_table("dense-right-capacities.tsv")
pairs = read_table("dense-23-17.tsv")
halves = [word for pop in (23,24) for word, _ in read_table(f"dense{pop}.tsv")]
assert [row[0] for row in data] == halves and len(set(halves)) == 2894
assert len(pairs) == len(set(pairs)) == 17 and list(sorted(pairs)) == pairs
contacts = {}
for left, right in pairs:
    contacts.setdefault(left, []).append(right)

def emit(name, deps, lines):
    header = [f"import {d}" for d in deps] + ["", f"namespace {namespace}",
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "open Erdos142Interval90.DenseRightSpectrum", "set_option maxRecDepth 131072",
        "set_option maxHeartbeats 0", ""]
    (build / f"{name}.lean").write_text("\n".join(header + lines + [f"end {namespace}", ""]),
        encoding="utf-8", newline="\n")
    stock.kernel(build, name)

base = "DenseRightScores"
emit_scores(base, caps, emit, "DenseRightSpectrum")

def check_page(start):
    tag = f"{start:04}"
    name = "DenseRightPage" + tag
    entries = data[start:start+32]
    groups, facts, lines = [], [], []
    for offset in range(0, len(entries), 4):
        group = f"values{tag}_{offset:02}"
        rows = []
        for left, maximum, witness, _ in entries[offset:offset+4]:
            keys = contacts.get(left, [])
            rows.append(f"⟨{left},{maximum},{witness},{keys}⟩")
        groups.append(group)
        facts.append(group + "Exact")
        lines += [f"private def {group} : List Entry := [" + ",".join(rows) + "]",
            f"private theorem {group}Exact : Accurate {group} :=",
            "  checked back_valid Back.rows (by decide +kernel)"]
    group = f"page{tag}"
    lines += [f"def {group} := " + fold(groups, lambda a,b: f"({a} ++ {b})"),
        f"theorem {group}Exact : Accurate {group} := " + fold(facts, lambda a,b: f"(combine {a} {b})")]
    emit(name, [base], lines)
    return name, group

with ThreadPoolExecutor(max_workers=2) as pool:
    pages = list(pool.map(check_page, range(0,len(data),32)))

root = "DenseRightAll"
decls = [name for _,name in pages]
out = ["def entries : List Entry := " + fold(decls, lambda a,b: f"({a} ++ {b})"),
       "theorem exact_entries : Accurate entries := " +
           fold([s+"Exact" for s in decls], lambda a,b: f"(combine {a} {b})"),
       "theorem distinct : (entries.map Entry.left).Nodup := by decide +kernel",
       "theorem cardinality : entries.length = 2894 := by decide +kernel",
       "def orientedContacts : List (Nat × Nat) := entries.flatMap (fun r => r.contacts.map (fun w => (r.left,w)))",
       "theorem contact_count : orientedContacts.length = 17 := by decide +kernel",
       "theorem contacts_distinct : orientedContacts.Nodup := by decide +kernel",
       "theorem sharp_histogram : [14,15,16,17].map (fun k => entries.countP " +
          "(fun r => decide (count r.left.testBit 0 45 = 23 ∧ r.maximum = k))) = [396,1905,582,9] := by decide +kernel",
       "theorem top24 : (entries.filter (fun r => decide (count r.left.testBit 0 45 = 24))).map " +
          "(fun r => (r.left,r.maximum)) = [(31804531573431,15),(32608170874599,14)] := by decide +kernel"]
emit(root,[m for m,_ in pages],out)
exports = ["exact_entries", "distinct", "cardinality", "contact_count", "contacts_distinct","sharp_histogram","top24"]
axioms = stock.audit(build,"AuditDenseRightAll",[(root, namespace+"."+d) for d in exports])
receipt = dict(run=os.environ["GITHUB_RUN_ID"],worker=os.environ["GITHUB_SHA"],compiler=version,
    command=sys.argv,source_records=sha256((HERE/"dense-right-capacities.tsv").read_bytes()).hexdigest(),
    source_contacts=sha256((HERE/"dense-23-17.tsv").read_bytes()).hexdigest(),
    fixed_halves=len(data),oriented_contacts=len(pairs),exports=exports,axioms=axioms,exit_status=0)
(build/"dense-right-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print(json.dumps(receipt),flush=True)
