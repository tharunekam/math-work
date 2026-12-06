"""Compose the completed census, crossing matrix, and 44-bound proof objects.

Arguments are separate extracted artifact directories, followed by a clean build
directory and the pinned Lean executable. No classification or certificate is
assumed at the join: each of 1,024 list equalities is proved by the kernel.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from native_project import configure

census, crossing, density, build, exe = (Path(p).resolve() for p in sys.argv[1:6])
stock, version, _ = configure(build, build, exe)
plan = json.loads((HERE.parent / "census/population22-frontier.json").read_bytes())
cr = json.loads((census / "full-population22.json").read_bytes())
bd = json.loads((crossing / "boundary-receipt.json").read_bytes())
de = json.loads((density / "complete44.receipt.json").read_bytes())
assert all(r["exit_status"] == 0 for r in [cr, bd, de])
assert cr["all_1024_prefixes"] and cr["profiles"] == bd["profiles"] == 265779
assert cr["catalogue_sha256"] == bd["catalogue_sha256"] == plan["catalogue_sha256"]
assert bd["mode"] == "full" and bd["matrix_pairs"] == 348**2 and bd["closure_checks"] == 22
assert de["unconditional_upper"] == 44 and de["resolution_operations"] == 5525286
# The platform text in --version may differ between immutable input artifacts.
assert all(stock.COMPILER in r["compiler"] for r in [cr, bd, de])

# Copy the actual transitive imports of the three root modules, avoiding unrelated
# audit modules with shared names. Reject divergent definitions even if both parse.
def restore(module):
    if module == "Std" or module in copied:
        return
    sources = [p / (module+".lean") for p in (census, crossing, density)
               if (p / (module+".lean")).is_file()]
    assert sources, module
    raw = sources[0].read_bytes()
    assert all(p.read_bytes() == raw for p in sources), module
    for child in stock.imports(sources[0]):
        restore(child)
    source = next(p for p in sources if p.with_suffix(".olean").is_file())
    shutil.copyfile(source, build / source.name)
    shutil.copyfile(source.with_suffix(".olean"), build / (module+".olean"))
    copied.add(module)

copied = set()
for root in ("Pop22Complete", "BoundaryAll22", "RemainingCases"):
    restore(root)
shutil.copyfile(HERE / "Boundary43Join.lean", build / "Boundary43Join.lean")
stock.kernel(build, "Boundary43Join")

NS = "Erdos142Interval90.Boundary"
CENSUS = "FourTermInterval.Population22Partition"
def write(name, deps, lines):
    data = ["import "+p for p in deps] + ["", "namespace "+NS+".Join43",
        "open FourTermInterval FourTermInterval.Extrema",
        "set_option maxHeartbeats 0","set_option maxRecDepth 65536",""] + lines + ["end "+NS+".Join43"]
    (build / (name+".lean")).write_text("\n".join(data)+"\n", encoding="utf-8", newline="\n")
    stock.kernel(build, name)

write("Join43Membership", ["Boundary43Join"], [
    "def Included (xs : List Nat) : Prop := ∀ w ∈ xs, w ∈ Exact22.words",
    "theorem combine {xs ys : List Nat} (lo : Included xs) (hi : Included ys) : Included (xs ++ ys) := by",
    "  intro w member", "  rcases List.mem_append.mp member with left | right",
    "  · exact lo w left", "  · exact hi w right"])

def balanced(items, f):
    if len(items)==1:
        return items[0]
    mid=len(items)//2
    return f(balanced(items[:mid],f),balanced(items[mid:],f))

def path_to_root(key, terms, label):
    if len(terms)==1:
        return label
    mid=len(terms)//2
    if key < mid:
        return "(List.mem_append_left _ " + path_to_root(key,terms[:mid],label) + ")"
    return "(List.mem_append_right _ " + path_to_root(key-mid,terms[mid:],label) + ")"

def section(i):
    lo, hi = plan["ranges"][i]
    lines = []
    for k in range(lo,hi):
        old=f"{CENSUS}.Pop22Key{k:04}.result.words"
        new=f"Exact22.key{k:04}"
        lines += [f"private theorem key{k:04} : Included {old} := by",
            f"  have same : {old} = {new} := by decide +kernel",
            "  intro word member", "  rw [same] at member",
            # Exact22.words is a balanced list of 32 sections, each of 32 keys.
            "  exact " + path_to_root(k//32,range(32),path_to_root(k%32,range(32),"member"))]
    name=f"Join43Range{i:02}"
    lines += [f"theorem range{i:02} : Included {CENSUS}.Pop22Range{i:02}.result.words :=",
        "  "+balanced([f"key{k:04}" for k in range(lo,hi)],lambda l,r:f"(combine {l} {r})")]
    write(name,["Join43Membership"],lines)
    return name

with ThreadPoolExecutor(max_workers=2) as pool:
    ranges=list(pool.map(section,range(len(plan["ranges"]))))
root="GeometricUpper43"
write(root,ranges,[
    "theorem aligned : Included "+CENSUS+".Pop22Complete.words :=",
    "  "+balanced([f"range{i:02}" for i in range(len(ranges))],lambda l,r:f"(combine {l} {r})"),
    "theorem upper43 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 43 :=",
    "  upper43_of_aligned aligned free"])
exports=stock.audit(build,"AuditUpper43",[(root,NS+".Join43."+n) for n in ("aligned","upper43")])
receipt={"worker":os.environ.get("GITHUB_SHA"),"compiler":version,"upper_bound":43,"exit_status":0,
    "input_sources":[cr["worker"],bd["source"],de["worker"]],"catalogue_sha256":cr["catalogue_sha256"],
    "matched_physical_initial_classes":1024,"profiles":265779,"axioms":exports,
    "formal_source_sha256":hashlib.sha256((build/(root+".lean")).read_bytes()).hexdigest()}
(build/"upper43.receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
