"""Compare bounded tape decoding on the actual original ranks and geometric boards."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
WORLD = HERE.parents[2]
sys.path.insert(0, str(WORLD / "row-cache"))
import hosted

def main():
    stage = Path(sys.argv[1]).resolve()
    stage.mkdir(parents=True, exist_ok=True)
    lean = str(Path(sys.argv[2]).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if version != hosted.VERSION:
        raise ValueError("Incorrect compiler")
    hosted.restore(stage)
    src = HERE.parent / "peer-prefix-tape" / "Rice.lean"
    subprocess.run(["node", str(HERE / "generate.js"), str(src), str(stage)], check=True)
    candidates = {"Original": src, "Fixed9x30": stage/"Fixed9x30.lean",
                  "Fixed14x30": stage/"Fixed14x30.lean"}
    env = dict(os.environ, LEAN_PATH=str(stage))
    receipts = []
    def build(name, source):
        p = stage/(name+".lean")
        p.write_text(source)
        cmd = [lean, "-j1", "-DElab.async=false", "-s", "131072", "-o", name+".olean", p.name]
        start = time.monotonic()
        run = subprocess.run(cmd, cwd=stage, env=env, capture_output=True, text=True)
        r = {"name":name, "command":cmd, "seconds":round(time.monotonic()-start,3),
             "source_sha256":sha256(p.read_bytes()).hexdigest(), "stdout":run.stdout,
             "stderr":run.stderr,"exit_code":run.returncode}
        if run.returncode == 0:
            r["olean_sha256"]=sha256((stage/(name+".olean")).read_bytes()).hexdigest()
        receipts.append(r)
        hosted.dump(stage/"checks.json", receipts)
        print(name, r["seconds"], run.returncode, flush=True)
        if run.returncode or run.stderr or "warning:" in run.stdout or "sorryAx" in run.stdout:
            raise ValueError(name+": "+run.stdout[-1200:]+run.stderr[-1200:])
        return r
    opts = hosted.OPTIONS
    for name, p in candidates.items():
        build("Tape"+name, p.read_text().replace("W40RiceTape", "W40Tape"+name))
    # Every stage boundary, every rank and every position are certified by kernel reduction.
    # Ten stage equalities per module to keep the checks bounded.
    for start in range(0,220,10):
        n = f"ExactRanks{start}"
        s = "import TapeOriginal\nimport TapeFixed9x30\nimport TapeFixed14x30\nnamespace "+n+"\n"
        for i in range(start,start+10):
            for label in ["Fixed9x30","Fixed14x30"]:
                s += opts+f"theorem eq{label}at{i} : W40Tape{label}.piece {i} = W40TapeOriginal.piece {i} := by decide +kernel\n"
        s += "end "+n+"\n#print axioms "+n+".eqFixed9x30at"+str(start)+"\n"
        build(n,s)
    stats=[]
    # Four genuine geometric board transitions, starting from the authenticated balanced seed.
    # Alternate compilation order to reduce timing-order confounding.
    for i in range(4):
        order=list(candidates)
        if i%2: order.reverse()
        row={"stage":i}
        for label in order:
            name=f"{label}Board{i}"
            old="W40DisjointInitial.normalized" if i==0 else f"{label}Board{i-1}.board.val"
            s=f"import Tape{label}\nimport DisjointInitial\n"
            if i: s+=f"import {label}Board{i-1}\n"
            s+=f"namespace {name}\nopen W40PackedBoard\n"+opts
            s+=f"def board : {{b : Board // sweep ((W40Tape{label}.span {i} 1).map W40Joint.read) ((1 <<< 17329)-1) {old} = b}} := by\n"
            s+="  refine ⟨?v,?same⟩\n  case same => conv => lhs; reduce\n"
            s+=f"end {name}\n#print axioms {name}.board\n"
            row[label]=build(name,s)["seconds"]
        name=f"BoardEquality{i}"
        s="".join(f"import {label}Board{i}\n" for label in candidates)+opts
        s+=f"theorem {name}.same : OriginalBoard{i}.board.val = Fixed9x30Board{i}.board.val ∧ OriginalBoard{i}.board.val = Fixed14x30Board{i}.board.val := ⟨rfl,rfl⟩\n#print axioms {name}.same\n"
        row["equality_olean"]=build(name,s)["olean_sha256"]
        stats.append(row)
        hosted.dump(stage/"physical-comparison.json",stats)
    report={"lean_version":version,"input_blob":"12a71c5da27ded12c1c59060b3deb5c7e8b91fae",
            "stages_per_tape":220,"rank_comparisons_per_tape":52664,"verified_tapes":2,
            "physical_stages":stats,"run":os.environ.get("GITHUB_RUN_ID"),"revision":os.environ.get("GITHUB_SHA"),
            "official_single_file_verdict":False}
    hosted.dump(stage/"verified-comparison.json",report)

if __name__=="__main__":
    main()
