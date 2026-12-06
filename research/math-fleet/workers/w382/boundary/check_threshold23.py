"""Compile a reusable exact mask-capacity oracle for every 23-site interval."""
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import sys

from check_positive_right import CENSUS, HERE
from native_project import configure


SIZE = 23
BITS = 2**SIZE
PAGE_BITS = 4096
SPACE = "Erdos142Interval90.SuffixSearch.Threshold23"
PREFIX = "Threshold23"


def geometric_tables():
    universe = (1 << BITS)-1
    columns = []
    for point in range(SIZE):
        stride = 1 << point
        # A column repeats stride zeroes followed by stride ones.
        if stride < 8:
            pattern = bytes([{1: 170, 2: 204, 4: 240}[stride]])*(BITS//8)
        else:
            pattern = (bytes(stride//8)+bytes([255])*(stride//8))*(BITS//(2*stride))
        columns.append(int.from_bytes(pattern, "little"))
    blocked = 0
    for d in range(1, (SIZE-1)//3+1):
        for a in range(SIZE-3*d):
            blocked |= columns[a] & columns[a+d] & columns[a+2*d] & columns[a+3*d]
    exact = [universe]
    for col in columns:
        exact = [((old & (universe ^ col)) | (new & col)) for old, new in
                 zip(exact+[0], [0]+exact)]
    original = json.loads((HERE/"threshold-23.json").read_bytes())
    planes = {}
    for level in range(1, 15):
        row = original["planes"][level]
        plane = exact[level] & (universe ^ blocked)
        def hash_bits(bits):
            return hashlib.sha256(bits.to_bytes(BITS//8,"little")).hexdigest()
        assert plane.bit_count() == row["legal_seeds"] and hash_bits(plane) == row["seed_sha256"]
        for j, col in enumerate(columns):
            plane |= (plane & (universe ^ col)) << (1 << j)
        assert plane.bit_count() == row["supporting_masks"] and hash_bits(plane) == row["upward_sha256"]
        planes[level] = plane.to_bytes(BITS//8,"little")
    return planes


def run(build, prior, exe):
    stock, version, restore = configure(build, prior, exe)
    folders = [HERE,CENSUS]+[HERE.parent/d for d in ("lean","unit","halves","forest","extrema","joins","affine")]
    staged=set()
    def stage(module):
        if module in staged or module in stock.BASE or module=="Std":
            return
        staged.add(module)
        name=module+".lean"
        source=next(path/name for path in folders if (path/name).is_file())
        shutil.copyfile(source,build/name)
        for child in stock.imports(source):
            stage(child)
    stage("ThresholdCapacity")
    restore("ThresholdCapacity")
    verified=[]
    def kernel(module, deps, lines):
        header=["import "+dep for dep in deps]+["", "namespace "+SPACE,
            "open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask FourTermInterval.AvailabilityCatalogue",
            "open Erdos142Interval90.TruthColumns Erdos142Interval90.Boundary",
            "open Erdos142Interval90.SuffixSearch Erdos142Interval90.SuffixSearch.ThresholdCapacity",
            "set_option maxHeartbeats 0", "set_option maxRecDepth 131072", ""]
        (build/(module+".lean")).write_text("\n".join(header+lines+["", "end "+SPACE,""]), encoding="utf-8", newline="\n")
        stock.kernel(build,module)
        verified.append(module)
        return module
    def pages(values, width):
        if len(values)==1:
            return values[0]
        mid=len(values)//2
        return f"(.split {mid*width} {pages(values[:mid],width)} {pages(values[mid:],width)})"

    final=[]
    planes=geometric_tables()
    for k, raw in planes.items():
        stem=PREFIX+"K"+str(k)
        cells=[]
        for offset in range(0,len(raw),PAGE_BITS//8):
            word=int.from_bytes(raw[offset:offset+PAGE_BITS//8],"little")
            value=("0" if word==0 else "(2^4096-1)" if word.bit_length()==4096 and
                   word.bit_count()==4096 else hex(word))
            cells.append(f"(.word {value})")
        shards=[]
        names=[]
        for first in range(0,len(cells),64):
            name=f"pages{k}Piece{first//64}"
            shards.append(kernel(stem+"Page"+str(first//64), ["ThresholdCapacity"],
                [f"def {name} : Pages := {pages(cells[first:first+64],PAGE_BITS)}"]))
            names.append(name)
        table=kernel(stem+"Data",shards,[f"def pages{k} : Pages := {pages(names,64*PAGE_BITS)}"])
        def close(j):
            return kernel(stem+"Close"+str(j),[table],[
                f"theorem closed{k}Pos{j} : shifted pages{k}.packed 23 {j} &&& pages{k}.packed "
                f"= shifted pages{k}.packed 23 {j} := by decide +kernel"])
        with ThreadPoolExecutor(max_workers=2) as pool:
            checks=list(pool.map(close,range(SIZE)))
        seed=kernel(stem+"Seeds",[table],[
            f"theorem seeds{k} : validMasks 23 {k} &&& pages{k}.packed = validMasks 23 {k} := by decide +kernel"])
        result=kernel(stem+"Checked",checks+[seed],[
            f"theorem closed{k} : Closed pages{k}.packed 23 := by",
            "  intro j small", "  match j with",
            *[f"  | {j} => exact closed{k}Pos{j}" for j in range(SIZE)],"  | j+23 => omega",
            f"theorem bound{k} (w : Nat) (inside : w < 2^23) (absent : pages{k}.lookup w = false) : "
            f"Local 23 w {k-1} := excluded pages{k} inside closed{k} seeds{k} absent"])
        final.append(result)
        print("certified physical masks at size",k,flush=True)
    def tree(levels):
        if not levels:
            return ".leaf", "True.intro"
        m=len(levels)//2
        k=levels[m]
        left,lp=tree(levels[:m])
        right,rp=tree(levels[m+1:])
        return f"(.branch {k-1} pages{k} {left} {right})", f"⟨bound{k}, {lp}, {rp}⟩"
    body,valid=tree(list(range(1,15)))
    # Even the unconditional ceiling 14 is obtained from the physical truth
    # table. Thinning a larger set would give a seed with 15 points.
    end=kernel("Threshold23Complete",final,[
        "theorem no15 : validMasks 23 15 = 0 := by decide +kernel",
        "theorem interval (s : Nat → Bool) (free : Free s 23) : count s 0 23 ≤ 14 := by",
        "  apply Nat.le_of_not_lt", "  intro large",
        "  obtain ⟨t, cnt, sub⟩ := thin s 0 23 15 (by omega)",
        "  have legal : Free t 23 := by", "    intro a d pos inside p0 p1 p2 p3",
        "    exact free a d pos inside (sub _ p0) (sub _ p1) (sub _ p2) (sub _ p3)",
        "  have present := valid_member legal cnt", "  rw [no15] at present", "  simp at present",
        "def decision : Tree := "+body,
        "theorem certified : decision.Certified 23 := "+valid,
        "def capacity (word : Nat) := decision.lookup word 14",
        "theorem capacity_valid : Oracle 23 capacity :=",
        "  oracle decision certified (fun _ => 14) (fun _ _ s free _ => interval s free)",
        "theorem suffix_valid : FourTermInterval.AvailabilityCatalogue.ValidScore 90 (score capacity) :=",
        "  score_valid capacity_valid"])
    names=[(end,SPACE+"."+k) for k in ("no15","interval","certified","capacity_valid","suffix_valid")]
    names+=[("ThresholdCapacity","Erdos142Interval90.SuffixSearch.ThresholdCapacity.excluded")]
    axioms=stock.audit(build,"AuditThreshold23",names)
    receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
                 positions=SIZE,domain=BITS,thresholds=len(planes),checks=SIZE*len(planes),
                 independent_tables_sha256=json.loads((HERE/"threshold-23.json").read_bytes())["independent"]["sha256"],
                 axioms=axioms,sources={m:hashlib.sha256((build/(m+".lean")).read_bytes()).hexdigest() for m in sorted(verified)},
                 exit_status=0)
    (build/"threshold-23-original.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k!="sources"}),flush=True)


if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
