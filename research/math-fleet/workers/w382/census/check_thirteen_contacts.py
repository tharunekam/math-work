"""Check the 13-point boundary classification against both original contact tables."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"boundary"))
from masked_partition_project import prepare, fold
from native_project import configure
from dense_scores import emit_scores
from fibre_archives import pack, restore

mode = sys.argv[1]
build, prior, lean, archives, output = (Path(s).resolve() for s in sys.argv[2:7])
build.mkdir(exist_ok=True, parents=True)
output.mkdir(exist_ok=True, parents=True)
source, run = os.environ["GITHUB_SHA"], os.environ["GITHUB_RUN_ID"]
space = "Erdos142Interval90.ThirteenContacts.Checked"
plan = json.loads((HERE/"thirteen-contact-lanes.json").read_bytes())
data = [tuple(map(int,l.split())) for l in (HERE/"thirteen-contact-work.tsv").read_text().splitlines()]
assert len(data) == 1186 and [r[0] for r in data] == sorted({r[0] for r in data})
assert sum(r[3] for r in data) == 550 and sum(r[4] for r in data) == 1
assert len(plan) == 12 and plan[0][0] == 0 and plan[-1][1] == len(data)
assert all(a[1] == b[0] for a,b in zip(plan,plan[1:]))
scores = "ThirteenContactScores"
if mode == "prepare":
    stock, version, caps, _, _ = prepare(build,prior,lean,"ThirteenContacts",space)
else:
    stock, version, _ = configure(build,prior,lean)
identity = dict(worker=source,run=run,compiler=version)
exts = {".lean",".olean",".command",".log",".jsonl"}
def emit(name, deps, lines):
    header = ["import "+m for m in dict.fromkeys(deps)] + ["","namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "open Erdos142Interval90.ThirteenContacts Erdos142Interval90.FixedFringe",
        "open Erdos142Interval90.FixedFringe.Thirteen", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 131072",""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["end "+space,""]),encoding="utf-8",newline="\n")
    stock.kernel(build,name)

def original_fringe():
    pin = json.loads((HERE.parent/"checker/stock-thirteen-fringe.json").read_bytes())
    assert (pin["run"],pin["job"],pin["receipt"]["exit_status"]) == (47641387438,146056378169,0)
    item = pin["artifact"]
    assert item["id"] == 15989613761
    raw = subprocess.check_output(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{item['id']}/zip"])
    assert "sha256:"+sha256(raw).hexdigest() == item["digest"] == "sha256:266d450842d39cce1af4189bd0d8e548165be1070a12c43514f8163371c302f8"
    with ZipFile(BytesIO(raw)) as z:
        modules = {}
        for path in z.namelist():
            leaf = PurePosixPath(path).name
            if leaf.startswith("ThirteenR") and leaf.endswith(".lean"):
                assert leaf not in modules
                modules[leaf] = z.read(path)
        for name,body in modules.items():
            (build/name).write_bytes(body)
    pages = sorted(Path(m).stem for m in modules if "Page" in m)
    assert len(pages) == 36
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda mod:stock.kernel(build,mod),pages))
    for need in (19,20):
        stock.kernel(build,f"ThirteenR{need}Complete")

forward = [[(sum(1<<(p-i*d) for i in range(3)),1<<(p+d)) for d in range(1,min(p//2,89-p)+1)] for p in range(90)]
def advance(past, point, banned):
    for mask, last in forward[point]:
        if past & mask == mask:
            banned |= last
    return banned

def prove(row):
    tail, nodes19, nodes20, _, _ = row
    anchor = tail << 22
    initial = 0
    for i in range(45):
        initial = advance(anchor,i,initial)
    name = f"ThirteenContactCase{tail}"
    lines = [f"private theorem initial{tail} : PrefixCatalogue.bans Back.rows {anchor} 45 = {initial} := by decide +kernel"]
    for demand, nodes in ((19,nodes19),(20,nodes20)):
        predicate = f"(accepts cases{demand} {tail})"
        # Make large reductions independently checkable while keeping simple cases in a single term.
        depth = min(8,max(0,(nodes//1800).bit_length()))
        def split(point,past,banned,need):
            code = past - anchor
            claim = f"classify backScore {predicate} Back.rows {90-point} {point} {past} {banned} {code} {need} = true"
            if point == 45+depth:
                term = "by decide +kernel"
            else:
                off = split(point+1,past,banned,need)
                args = (f"(score := backScore) (accept := {predicate}) (table := Back.rows) "
                        f"(left := {89-point}) (point := {point}) (prior := {past}) "
                        f"(banned := {banned}) (code := {code}) (need := {need-1})")
                if banned & (1<<point):
                    term = f"classify_blocked {args} (by decide +kernel) {off}"
                else:
                    new = past | (1<<point)
                    on = split(point+1,new,advance(new,point,banned),need-1)
                    term = f"classify_split {args} {off} {on}"
            label = f"branch{tail}k{demand}x{len(lines)}"
            lines.append(f"private theorem {label} : {claim} := {term}")
            return label
        root = split(45,anchor,initial,demand)
        lines.extend([f"theorem tail{tail}k{demand} : Covered {demand} cases{demand} {tail} := by",
            f"  apply of_check (by decide) back_valid Back.rows",
            f"  rw [initial{tail}]",f"  exact {root}"])
    emit(name,[scores],lines)
    return name

def lane(lo,hi,index):
    local = data[lo:hi]
    with ThreadPoolExecutor(max_workers=2) as pool:
        cases = list(pool.map(prove,local))
    labels = [r[0] for r in local]
    name = f"ThirteenContactRange{index:02}"
    # The list and the proof have precisely the same balanced concatenation.
    tree = fold([f"[{t}]" for t in labels],lambda a,b:f"({a} ++ {b})")
    lines = [f"def rows{index:02} : List Nat := {tree}"]
    for k in (19,20):
        term = fold([f"(one tail{t}k{k})" for t in labels],lambda a,b:f"(join {a} {b})")
        lines.append(f"theorem range{index:02}k{k} : Listed {k} cases{k} rows{index:02} := {term}")
    emit(name,cases,lines)
    return name

if mode == "prepare":
    original_fringe()
    # These imports also expose the two stock certificate lists in the generated score module.
    bridge = "ThirteenContactInputs"
    (build/(bridge+".lean")).write_text("import ThirteenContacts\nimport ThirteenR19Complete\nimport ThirteenR20Complete\n",newline="\n")
    stock.kernel(build,bridge)
    emit_scores(scores,caps,emit,bridge)
    # This case has exactly one right-hand set of population 20.
    pilot = next(r for r in data if r[0] == 2999143)
    assert pilot[4] == 1
    pilot_module = prove(pilot)
    declarations = [(pilot_module,space+f".tail2999143k{k}") for k in (19,20)]
    audit = stock.audit(build,"AuditThirteenContactPilot",declarations)
    meta = dict(identity,kind=mode,calibration=pilot[0],axioms=audit,exit_status=0)
    name = "contacts-base"
    files = [p for p in build.iterdir() if p.suffix in exts]
elif mode == "part":
    index = int(sys.argv[7])
    lo,hi = plan[index]
    restore(archives/"contacts-base.zip",build,dict(identity,kind="prepare",exit_status=0))
    before = {p.name for p in build.iterdir()}
    root = lane(lo,hi,index)
    audit = stock.audit(build,"Audit"+root,[(root,space+f".range{index:02}k{k}") for k in (19,20)])
    meta = dict(identity,kind=mode,index=index,lo=lo,hi=hi,root=root,axioms=audit,exit_status=0)
    name = f"contacts-part-{index}"
    files = [p for p in build.iterdir() if p.name not in before and p.suffix in exts]
elif mode == "join":
    restore(archives/"contacts-base.zip",build,dict(identity,kind="prepare",exit_status=0))
    deps = []
    for index,(lo,hi) in enumerate(plan):
        row = restore(archives/f"contacts-part-{index}.zip",build,dict(identity,kind="part",index=index,lo=lo,hi=hi,exit_status=0))
        deps.append(row["root"])
    root = "ThirteenContactsComplete"
    chunks = fold([f"rows{i:02}" for i in range(len(plan))],lambda a,b:f"({a} ++ {b})")
    lines = [f"def tails : List Nat := {chunks}",
        "theorem classified : Erdos142Interval90.TruthColumns.validMasks 23 13 = Erdos142Interval90.TwoBlockCensus.listed tails := by decide +kernel"]
    for k,b in ((19,5),(20,3)):
        proof = fold([f"range{i:02}k{k}" for i in range(len(plan))],lambda a,b:f"(join {a} {b})")
        lines.extend([f"theorem complete{k} : Listed {k} cases{k} tails := {proof}",
            f"theorem early{k} {{s : Nat → Bool}} (free : Free s 90) (tail : count s 22 23 = 13) (enough : {k} ≤ count s 45 45) : count s 0 22 ≤ {b} :=",
            f"  front_of_at_least (front classified complete{k} checked{k}) free tail enough"])
    lines.extend(["theorem total_le39 {s : Nat → Bool} (free : Free s 90) (first : count s 0 45 = 21)",
        "    (tail : count s 22 23 = 13) : count s 0 90 ≤ 39 := by",
        "  have split := count_append s 0 22 23", "  have total := count_append s 0 45 45",
        "  by_cases enough : 19 ≤ count s 45 45","  · have small := early19 free tail enough","    omega","  · omega"])
    emit(root,deps,lines)
    exports = ("classified","complete19","complete20","early19","early20","total_le39")
    audit = stock.audit(build,"Audit"+root,[(root,space+"."+n) for n in exports])
    meta = dict(identity,kind=mode,patterns=len(data),right19_pairs=550,right20_pairs=1,root=root,axioms=audit,exit_status=0)
    name = "contacts-complete"
    files = [p for p in build.iterdir() if p.name.startswith((root,"Audit"+root)) and p.suffix in exts]
else:
    raise ValueError(mode)
digest = pack(output/(name+".zip"),files,meta)
report = dict(meta,archive_sha256=digest,command=sys.argv)
(output/(name+".json")).write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report),flush=True)
