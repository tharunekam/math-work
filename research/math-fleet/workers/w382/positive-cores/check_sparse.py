"""Check all 392 unsplit anchors and the induced 3,506 exact physical prefixes in stock Lean."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"erasures"))
from verify import all_rows,verify_tree
sys.path.insert(0,str(HERE.parent/"unit"))
from render import geometry
spec=importlib.util.spec_from_file_location("pinned",HERE.parent/"extrema"/"check.py")
stock=importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
NS="Erdos142Interval90.UnitCover.CompleteSparse"
FLAGS="set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n"
build=Path(sys.argv[1]).resolve()
prior=Path(sys.argv[2]).resolve()
assert json.loads((build/"plan.json").read_bytes())["worker"]=="fc105956bbf4a0a863ba88fad6ab32f2a39f6081"
version=subprocess.check_output(["lean","+"+stock.PIN,"--version"],text=True).strip()
assert stock.COMPILER in version


def existing(module):
    if (build/(module+".olean")).is_file() or module=="Std":
        return
    path,expected=stock.BASE[module]
    data=(prior/path).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==expected
    source=build/(module+".lean")
    source.write_bytes(data)
    for dependency in stock.imports(source):
        existing(dependency)
    stock.kernel(build,module)


def write(name,imports,body):
    source=("".join("import "+m+"\n" for m in imports)+"\nnamespace "+NS+"\n"
            +"open FourTermInterval\n"+FLAGS+"\n"+body+"\nend "+NS+"\n")
    (build/(name+".lean")).write_text(source)


def parallel(names):
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda n:stock.kernel(build,n),names))


def combined(module,parts):
    words=" ++ ".join(x+".words" for x in parts)
    proof=parts[-1]+".all"
    for g in reversed(parts[:-1]):
        proof=f"for_masks_append {g}.all ({proof})"
    return f"namespace {module}\n\ndef words := {words}\n\ntheorem all : ForMasks words := {proof}\n\nend {module}\n"


existing("WindowBound90")
for module,source in [("UnitCover",HERE.parent/"unit"/"UnitCover.lean"),("PositiveSuffix",HERE/"PositiveSuffix.lean")]:
    shutil.copyfile(source,build/(module+".lean"))
    stock.kernel(build,module)
origin=HERE.parent/"erasures"/"spread21"
raw=gzip.decompress((origin/"physical-trees.jsonl.gz").read_bytes())
assert hashlib.sha256(raw).hexdigest()==json.loads((origin/"receipt.json").read_bytes())["trace_sha256"]
tape=list(map(json.loads,raw.splitlines()))
cores=json.loads((HERE/"source-cores.json").read_bytes())["certificates"]
assert len(tape)==len(cores)==1011
associations=defaultdict(list)
used=set()
for line in (HERE/"single-leaf-assignment.txt").read_text().splitlines():
    m,i=map(int,line.split())
    assert m not in used and m.bit_count()==21 and m.bit_length()<=45
    assert not any(m&(m>>d)&(m>>(2*d))&(m>>(3*d)) for d in range(1,15))
    used.add(m)
    associations[i].append(m)
assert len(used)==3506
rows=all_rows()
cases=[]
for i,(m,t) in enumerate(tape):
    if t[0]!="l":
        continue
    anchor=cores[i]["anchor"]
    assert t[1]==1 and cores[i]["prefix"]==m and anchor&m==anchor
    assert associations[i] and all(q&anchor==anchor for q in associations[i])
    verify_tree(t,anchor,19,rows)
    cases.append((i,anchor,t[2]))
assert len(cases)==len(associations)==392
origins=geometry()
needed=sorted({j for _,_,ids in cases for j in ids})
atoms=[]
for j in range(0,len(needed),40):
    name=f"SparseAtoms{j//40:03}"
    atoms.append(name)
    definitions=[]
    for idx in needed[j:j+40]:
        a,d,w,cap,bits=origins[idx]
        definitions.append(f"def row{idx} : Cell := fromWindow ⟨{a},{d},{w},{cap},1⟩ {bits} "
                           "(by decide +kernel) (by decide +kernel)")
    write(name,["PositiveSuffix"],"\n\n".join(definitions))
parallel(atoms)
write("SparseAtoms",atoms,"")
stock.kernel(build,"SparseAtoms")
groups=[]
for start in range(0,len(cases),8):
    chunk=cases[start:start+8]
    group=f"SparseGroup{start//8:03}"
    groups.append(group)
    sections=[]
    proofs=[]
    for i,anchor,ids in chunk:
        label=f"P{i:04}"
        proofs.append(label)
        bank="["+",".join(f"row{j}" for j in ids)+"]"
        words="["+",".join(map(str,associations[i]))+"]"
        sections.append(f"namespace {label}\n\ndef anchor : Nat := {anchor}\n\ndef words : List Nat := {words}\n\n"
                        "private theorem ground : Upper (initial anchor) (absent anchor) "
                        f"(count anchor.testBit 0 45 + 19) := leaf {bank} (by decide +kernel)\n\n"
                        "theorem suffix : SuffixCase anchor := by\n  intro s free retain\n"
                        "  exact suffix_of_positive ground free retain\n\n"
                        "theorem all : ForMasks words := for_masks_of_anchor suffix (by decide +kernel)\n\n"
                        f"end {label}\n")
    write(group,["SparseAtoms"],"\n".join(sections)+"\n"+combined(group,proofs))
parallel(groups)
roots=[]
for start in range(0,len(groups),8):
    root=f"SparseJoin{start//8:02}"
    chunk=groups[start:start+8]
    write(root,chunk,combined(root,chunk))
    stock.kernel(build,root)
    roots.append(root)
name="SparsePositive3506"
write(name,roots,combined(name,roots))
stock.kernel(build,name)
base="Erdos142Interval90.UnitCover."
declarations=[("PositiveSuffix",base+k) for k in ("suffix_of_positive","total_of_positive","for_masks_of_anchor")]
declarations.append((name,NS+"."+name+".all"))
receipt=dict(worker=os.environ["GITHUB_SHA"],version=version,profiles=len(used),certificates=len(cases),
             distinct_physical_rows=len(needed),groups=len(groups),exports=stock.audit(build,"AuditSparse3506",declarations),
             source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob("Sparse*.lean"))},
             exit_status=0)
(build/"sparse-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({k:v for k,v in receipt.items() if k!="source_sha256"},indent=2),flush=True)
