#!/usr/bin/env python3
"""Measure one sequential pinned Lean build, reading artifacts from the named results dir.

Run with lake env python3 check.py results after copying generated Lean files into
the current formal-conjectures checkout. All actual compiler outputs are preserved.
"""
import json, os, re, subprocess, sys, time
from pathlib import Path

def main():
    out=Path(sys.argv[1]).resolve()
    manifest=json.loads((out/"manifest.json").read_text())
    groups=manifest["block_modules"]
    modules=["ElementaryECPP","ComputedTrace","VerifiedSegment","SegmentCore","HeadStates",*groups,"HeadProof"]
    names={"ElementaryECPP":["W39ElementaryECPP.prime_order_bound","W39ElementaryECPP.prime_of_reduced_torsion"],"ComputedTrace":["Hex.ECPP.secant_rep","Hex.ECPP.tangent_rep","Hex.ECPP.computedAdd_rep"],"VerifiedSegment":["Hex.ECPP.replayBits_rep"],"SegmentCore":["W39Segment.advance"],"HeadStates":[],"HeadProof":["W39HardRow.head_prime"]}
    for i,g in enumerate(groups,1):
        names[g]=["W39HardRow.ok%03d"%s["index"] for s in manifest["segments"] if s["module"]==i]
    env={**os.environ,"LEAN_PATH":str(Path.cwd())+os.pathsep+os.environ.get("LEAN_PATH","")}
    allstats={}
    start=time.monotonic()
    for name in modules:
        if time.monotonic()-start>1200: raise SystemExit("20-minute whole compilation budget exhausted")
        if name in ("ElementaryECPP","ComputedTrace","VerifiedSegment","SegmentCore"):
            with Path(name+".lean").open("a") as f:
                for n in names[name]: print("\n#print axioms "+n,file=f)
        cmd=["/usr/bin/time","-o",str(out/(name+".time")),"-f","elapsed_seconds=%e user_seconds=%U sys_seconds=%S max_rss_kib=%M","timeout","--kill-after=10s","100s","lean","-o",name+".olean",name+".lean"]
        p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        raw=p.stdout.decode(errors="replace")
        (out/(name+".log")).write_bytes(p.stdout)
        check={}
        passed=p.returncode==0
        for n in names[name]:
            dep=re.findall("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",raw)
            no=re.findall("'"+re.escape(n)+r"' does not depend on any axioms",raw)
            if len(dep)+len(no)!=1: passed=False; continue
            ax=sorted([a.strip() for a in dep[0].split(",") if a.strip()]) if dep else []
            if set(ax)-{"Classical.choice","propext","Quot.sound"}: passed=False
            check[n]=ax
        stats={"exit":p.returncode,"passed":passed,"time":(out/(name+".time")).read_text().strip(),"axioms":check}
        allstats[name]=stats
        (out/"timings.json").write_text(json.dumps(allstats,indent=2)+"\n")
        print("MODULE",name,stats["exit"],stats["time"],"audited",len(check),flush=True)
        for line in raw.splitlines():
            if not passed or "depends on axioms:" in line or "does not depend on any axioms" in line:
                print(line)
        if not passed: raise SystemExit(name+" failed")
    print("HEAD_ROW_CONDITIONAL_PASS elapsed_s="+str(round(time.monotonic()-start,3)),flush=True)
if __name__=="__main__":
    main()
