"""Compile the original coordinates of all 637,951 residual 22-by-19 pairs."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent/"census"
sys.path.insert(0, str(CENSUS))
from native_project import configure

build, prior, executable = (Path(s).resolve() for s in sys.argv[1:4])
stock, compiler, restore = configure(build, prior, executable)
for name in ("Parity","Orientation"):
    shutil.copyfile(HERE.parent/"lean"/(name+".lean"), build/(name+".lean"))
shutil.copyfile(HERE/"CrossingWitness.lean", build/"CrossingWitness.lean")
restore("CrossingWitness")
ns = "Erdos142Interval90.CrossingWitness"
scope = ns+".Population22_19"
output = build/"physical-data"
output.mkdir(exist_ok=True)
plan = json.loads((HERE/"paired-22-19/complete.json").read_bytes())
assert plan["coordinate_verified_pairs"] == 637951


def kernel(name, modules, lines):
    imports = ["import "+x for x in modules]
    text = imports+["", "namespace "+scope, "open "+ns, "open FourTermInterval FourTermInterval.Extrema",
                    "set_option maxRecDepth 65536","set_option maxHeartbeats 0", ""]+lines+["", "end "+scope, ""]
    (build/(name+".lean")).write_text("\n".join(text), encoding="utf-8",newline="\n")
    stock.kernel(build,name)
    return name


def append(names):
    if len(names)==1:
        return names[0]
    mid=len(names)//2
    return f"({append(names[:mid])} ++ {append(names[mid:])})"


def join(name, pairs):
    if len(pairs) == 1:
        row, fact = pairs[0]
        return [f"def {name} := {row}", f"theorem {name}Checked : {name}.all Witness.valid = true := {fact}"]
    return [f"def {name} : List Witness := "+append([row for row,_ in pairs]),
            f"theorem {name}Checked : {name}.all Witness.valid = true := by",
            f"  unfold {name}",
            "  simp only [List.all_append, "+", ".join(fact for _,fact in pairs)+", Bool.and_self]"]


def page_group(args):
    k, pos, rows = args
    stem=f"Residual{k:02}Group{pos:04}"
    lines=[]
    pages=[]
    for start in range(0,len(rows),96):
        name=f"rows{k:02}_{pos:04}_{start//96:02}"
        dec=",".join(f"⟨{l},{r},{a},{d}⟩" for l,r,a,d in rows[start:start+96])
        lines += [f"def {name} : List Witness := [{dec}]",
                  f"theorem {name}Pass : {name}.all Witness.valid = true := by decide +kernel"]
        pages.append((name,name+"Pass"))
    family=f"family{k:02}_{pos:04}"
    return kernel(stem,["CrossingWitness"],lines+join(family,pages)),(family,family+"Checked")


cases=[]
digests=[]
pair_count=0
for block in range(8):
    start = block*8
    subprocess.run(["node",str(HERE/"build_paired_22_19.mjs"),str(start),str(start+8),str(output)],check=True)
    descriptors=json.loads((HERE/f"paired-22-19/block-{block:02}.json").read_bytes())
    for k in range(start,start+8):
        rawfile=output/f"witnesses-{k}.tsv"
        raw=rawfile.read_bytes()
        receipt=descriptors[k-start]
        assert receipt["prefix"]==k and hashlib.sha256(raw).hexdigest()==receipt["sha256"]
        rows=[tuple(map(int,l.split())) for l in raw.splitlines()]
        assert len(rows)==receipt["pairs"]
        digests.append(f"{k} {len(rows)} {receipt['sha256']}\n")
        pair_count+=len(rows)
        groups=[(k,i//1536,rows[i:i+1536]) for i in range(0,len(rows),1536)]
        with ThreadPoolExecutor(max_workers=2) as pool:
            pages=list(pool.map(page_group,groups))
        name=f"class{k:02}"
        if pages:
            lines=join(name,[pair for _,pair in pages])
            imports=[mod for mod,_ in pages]
        else:
            lines=[f"def {name} : List Witness := []", f"theorem {name}Checked : {name}.all Witness.valid = true := rfl"]
            imports=["CrossingWitness"]
        module=kernel(f"ResidualClass{k:02}",imports,lines)
        cases.append((module,(name,name+"Checked")))
    print(json.dumps(dict(complete_prefixes=start+8,actual_pairs=pair_count)),flush=True)
assert pair_count==637951
assert hashlib.sha256("".join(digests).encode()).hexdigest()==plan["sorted_case_manifest_sha256"]
source=kernel("AllResidual22_19",[mod for mod,_ in cases],join("originalRows",[pair for _,pair in cases])+[
    "theorem excludes {r : Witness} (listed : r ∈ originalRows) {s : Nat → Bool} (free : Free s 90)",
    "    (front : mask s 0 45 = r.left) (back : mask (Erdos142Interval90.Orientation.reflect 90 s) 0 45 = r.right) : False :=",
    "  excludes_of_list originalRowsChecked listed free front back",
])
axioms=stock.audit(build,"AuditAllResidual22_19",[(source,scope+".excludes"),(source,scope+".originalRowsChecked")])
record=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=compiler,command=sys.argv,
            classes=64,ordered_pairs=pair_count,manifest_sha256=plan["sorted_case_manifest_sha256"],
            axioms=axioms,exit_status=0,stock_domain_completeness=False)
(build/"all-residual-22-19.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
