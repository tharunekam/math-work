"""Measure how often to normalize the full bitboard, using real consecutive prefix-tape pieces."""
import json
import lzma
import os
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BENCHMARK = runpy.run_path(str(HERE.parent/"propagation-benchmark"/"measure.py"))
GATED_SOURCE = "c242bbbc4254b85e591c7d1d316b39109284c13874bd11f4ffd99f70abe29cfb"
N = 12
OPTIONS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"


def main():
    dest, lean = Path(sys.argv[1]).resolve(),sys.argv[2]
    dest.mkdir(parents=True,exist_ok=True)
    tester=BENCHMARK["restore"]
    tester(BENCHMARK["SEED"],dest,lambda n:n!="DisjointInitial.olean")
    tester(BENCHMARK["JOINT"],dest,lambda n:n=="DisjointInitial.olean")
    inp=HERE.parent/"specialized-certificate"/(BENCHMARK["PROBLEM"]+".xz")
    raw=lzma.decompress(inp.read_bytes())
    if sha256(raw).hexdigest()!=GATED_SOURCE:
        raise ValueError("Unexpected mathematical source")
    text=raw.decode()
    end="end W40DisjointInitial\n"
    start=text.index(end,text.index("namespace W40DisjointInitial\n"))+len(end)
    numerator=text.index(OPTIONS+"def b1 :=",start)
    b="import DisjointInitial\n"+text[start:numerator]+"end W40WaveTape\n"
    if b.count("def advance ")!=1 or "W40TrieFastSweep.sweepFast ((W40RiceTape.span page length).map read)" not in b:
        raise ValueError("Incorrect physical geometric transition")
    env=dict(os.environ,LEAN_PATH=str(dest))
    if BENCHMARK["VERSION"] not in subprocess.check_output([lean,"--version"],text=True):
        raise ValueError("Incorrect Lean compiler")
    records={}
    def check(name,source):
        (dest/(name+".lean")).write_text(source)
        timefile=dest/(name+".timing")
        cmd=[lean,"-j1","-s","131072","-o",name+".olean",name+".lean"]
        start=time.monotonic()
        r=subprocess.run(["/usr/bin/time","-v","-o",str(timefile)]+cmd,cwd=dest,env=env,text=True,capture_output=True)
        elapsed=round(time.monotonic()-start,3)
        maximum=int(re.search(r"Maximum resident set size \(kbytes\): (\d+)",timefile.read_text())[1])
        rec={"source_sha256":sha256(source.encode()).hexdigest(),"args":cmd[1:],"seconds":elapsed,
             "max_rss_kib":maximum,"exit":r.returncode,"stdout":r.stdout,"stderr":r.stderr}
        records[name]=rec
        print("W40_INTERVAL_MEASUREMENT="+json.dumps({name:rec}),flush=True)
        if r.returncode or r.stderr or "warning:" in r.stdout or "sorryAx" in r.stdout:
            raise ValueError("Kernel failure in "+name)
        obj=(dest/(name+".olean")).read_bytes()
        rec.update(olean_bytes=len(obj),olean_sha256=sha256(obj).hexdigest())
    check("GroupBasis",b)
    check("IntervalAlgebra",(HERE/"IntervalAlgebra.lean").read_text())
    for span in [1,2,3,4]:
        ns=f"W40Interval{span}"
        code=f"import IntervalAlgebra\nnamespace {ns}\nopen W40WaveTape W40PackedBoard W40IntervalAlgebra\n"
        stages=N//span
        for ix in range(stages):
            old="initial" if ix==0 else f"cut{ix}"
            k=ix+1
            a=ix*span
            code+=OPTIONS+f"def p{k} : {{b : Board // evolve {a} {span} {old}.val = b}} := by\n  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n"
            code+=f"def cut{k} := advance {old} {a} {span} p{k}\n"
            code+=f"theorem eq{k} : cut{k}.val = ordered {k*span} :=\n"
            if ix==0:
                code+=f"  p{k}.property.symm.trans (segment {a} {span})\n"
            else:
                code+=f"  p{k}.property.symm.trans ((congrArg (evolve {a} {span}) eq{ix}).trans (segment {a} {span}))\n"
        code+=f"end {ns}\n#print axioms {ns}.eq{stages}\n"
        check("Group"+str(span),code)
    proof="".join(f"import Group{k}\n" for k in [1,2,3,4])+"namespace W40IntervalComparison\n"
    for span in [2,3,4]:
        proof+=f"theorem same{span} : W40Interval{span}.cut{N//span}.val = W40Interval1.cut{N}.val := W40Interval{span}.eq{N//span}.trans W40Interval1.eq{N}.symm\n"
    proof+="end W40IntervalComparison\n#print axioms W40IntervalComparison.same4\n"
    check("Identical",proof)
    out={"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"candidate":GATED_SOURCE,
         "first_tape_pieces":N,"row_visits":2880,"input_and_order_identical":True,"direct_kernel_equalities":3,
         "results":records}
    (dest/"summary.json").write_text(json.dumps(out,indent=2)+"\n")
    print("W40_INTERVAL_RESULT="+json.dumps(out,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
