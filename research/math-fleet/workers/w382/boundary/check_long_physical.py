"""Kernel-check each reachable long mask and build one total scoring function."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from accepted_capacities import restore_capacities
from native_project import configure
from rank20_kernel import restore_twenty

SPACE = "Erdos142Interval90.LongCapacity.Physical"
build, prior, executable = (Path(arg).resolve() for arg in sys.argv[1:4])
stock, version, restore = configure(build, prior, executable)
caps = restore_capacities(build, version)["capacities"]
sources = [HERE, CENSUS]+[HERE.parent/k for k in ("lean", "forest", "unit", "extrema", "affine", "joins", "halves")]
seen = set()


def copy(module):
    if module == "Std" or module in stock.BASE or module in seen:
        return
    seen.add(module)
    path = next(d/(module+".lean") for d in sources if (d/(module+".lean")).is_file())
    shutil.copyfile(path, build/path.name)
    for imported in stock.imports(path):
        copy(imported)


copy("LongCapacity")
restore("LongCapacity")
small = restore_twenty(build, version)
manifest = json.loads((HERE/"matrix/long-capacities.json").read_bytes())


def read(name):
    path = "matrix/"+name
    data = (HERE/path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == manifest["sha256"][path]
    return [tuple(map(int, line.split())) for line in data.splitlines()]


roots = read("long-capacities.tsv")
splits = read("long-deletions.tsv")
terminals = read("long-terminals.tsv")
assert len(roots) == 4603 and len(splits) == 9384 and len(terminals) == 29295
for data in (roots, splits, terminals):
    assert [r[0] for r in data] == sorted({r[0] for r in data})


def source(name, imports, lines):
    header = ["import "+mod for mod in sorted(set(imports))]+[
        "", "namespace "+SPACE, "open FourTermInterval FourTermInterval.Extrema",
        "open FourTermInterval.Capped FourTermInterval.GroupedMask Erdos142Interval90.LongCapacity",
        "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["", "end "+SPACE, ""]),
                                      encoding="utf-8", newline="\n")
    stock.kernel(build, name)
    return name


base = "PhysicalLongBase"
source(base, ["LongCapacity", "MaskCapacity20Complete", "ForwardCap45"], [
    "abbrev cap20 := MaskCapacity.Table20.cap",
    "theorem oracle20 : Oracle 20 cap20 := MaskCapacity.Table20.upper",
    f"def sizes : List Nat := {caps}",
    "theorem known : CapsValid sizes := ForwardCap45.all",
    "def fallback : Envelope where",
    "  value := fun w => total cap20 sizes w 0 [20,20,5]",
    "  valid := fun _ => from_tiles oracle20 known [20,20,5] (by decide) (Nat.le_refl _)",
])
generic = stock.audit(build, "AuditLongBase", [("LongCapacity","Erdos142Interval90.LongCapacity."+k)
                     for k in ("from_tiles","relax","Envelope.insert","weight_valid","attained")])


def intervals(word):
    """Find the cheapest disjoint covering of all 45 positions, including zeros."""
    best = [0]*46
    count = [0]*46
    last = [0]*46
    for end in range(1, 46):
        entry = (100, 100, 0)
        for length in range(1, end+1):
            start = end-length
            value = small[(word >> start) & ((1 << length)-1)] if length <= 20 else caps[length]
            proposal = (best[start]+value, count[start]+1, length)
            if proposal < entry:
                entry = proposal
        best[end], count[end], last[end] = entry
    parts = []
    end = 45
    while end:
        parts.append(last[end])
        end -= last[end]
    return parts[::-1], best[45]


facts = {}
plans = set()
width = 128
jobs = []
for offset in range(0, len(terminals), width):
    module = f"PhysicalLongTiles{offset//width:03}"
    lines = []
    for word, bound in terminals[offset:offset+width]:
        parts, price = intervals(word)
        assert sum(parts) == 45 and price <= bound
        plans.add(tuple(parts))
        name = f"tile{word}"
        lines.append(f"theorem {name} : Local 45 {word} {bound} :=")
        lines.append(f"  from_tiles oracle20 known {parts} (by decide +kernel) (by decide +kernel)")
        facts[word] = (bound, name, module)
    jobs.append((module, [base], lines))


def batch(jobs):
    with ThreadPoolExecutor(max_workers=2) as pool:
        return list(pool.map(lambda args: source(*args), jobs))


leaf_modules = batch(jobs)
assert len(plans) == 78
print(json.dumps(dict(terminal_bounds=len(terminals), partitions=len(plans), leaf_modules=len(leaf_modules))), flush=True)
branch_modules = []
for population in sorted({w.bit_count() for w, *_ in splits}):
    layer = [r for r in splits if r[0].bit_count() == population]
    jobs = []
    for pos in range(0, len(layer), width):
        module = f"PhysicalLongCuts{population:02}_{pos//width:03}"
        imports = {base}
        lines = []
        for word, bound, a, d in layer[pos:pos+width]:
            name = f"cut{word}"
            assert 0 < d and a+3*d < 45
            children = []
            for site in range(a,a+4*d,d):
                assert (word >> site) & 1
                child = word ^ (1 << site)
                price, lemma, owner = facts[child]
                assert price <= bound
                imports.add(owner)
                children.append(lemma if price == bound else f"(relax {lemma} (by decide +kernel))")
            lines.extend([f"theorem {name} : Local 45 {word} {bound} :=",
                f"  by_progression (a := {a}) (d := {d}) (by decide) (by decide) "+" ".join(children)])
            if word not in facts or bound < facts[word][0]:
                facts[word] = (bound, name, module)
        jobs.append((module, imports, lines))
    branch_modules.extend(batch(jobs))
    print(f"checked all {len(layer)} deletion nodes with {population} available sites", flush=True)

root_modules = []
for pos in range(0, len(roots), width):
    mod = f"PhysicalLongRoots{pos//width:03}"
    imports = {base}
    lines = []
    for word, k, witness in roots[pos:pos+width]:
        bound, proof, owner = facts[word]
        assert bound == k and witness.bit_count() == k and witness & word == witness
        assert all(not (witness & (witness >> d) & (witness >> (2*d)) & (witness >> (3*d))) for d in range(1,15))
        imports.add(owner)
        lines += [f"theorem lower{word} : Attained {word} {k} :=",
                  f"  attained (w := {witness}) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                  f"theorem sharp{word} : Local 45 {word} {k} ∧ Attained {word} {k} := ⟨{proof}, lower{word}⟩"]
    root_modules.append(source(mod, imports, lines))

joins = []
def tree(rows):
    if not rows:
        return "fallback"
    mid = len(rows)//2
    word, k, _ = rows[mid]
    left, right = tree(rows[:mid]), tree(rows[mid+1:])
    name = f"tree{word}"
    joins.append(f"private def {name} : Envelope := Envelope.insert {word} {k} sharp{word}.1 {left} {right}")
    return name

root = tree(roots)
joins += [f"def table := {root}", "theorem valid : AvailabilityCatalogue.ValidScore 45 (weight table) := weight_valid table"]
end = source("PhysicalLongComplete", root_modules, joins)
exports = stock.audit(build, "AuditLongFinal", [(end, SPACE+".valid")])
proofs = [(root_modules[i//width], SPACE+f".sharp{r[0]}") for i,r in enumerate(roots)]
for pos in range(0,len(proofs),64):
    exports.update(stock.audit(build,f"PhysicalLongAudit{pos//64:03}",proofs[pos:pos+64]))
record = dict(worker=os.environ["GITHUB_SHA"], compiler=version, command=sys.argv,
              run=os.environ["GITHUB_RUN_ID"], roots=len(roots), tiles=len(terminals), deletions=len(splits),
              distinct_partitions=len(plans), modules=2+len(leaf_modules)+len(branch_modules)+len(root_modules),
              generic_axioms=generic, axioms=exports, exit_status=0)
(build/"physical-long-capacities.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps({k:v for k,v in record.items() if k not in ("axioms","generic_axioms")}), flush=True)
