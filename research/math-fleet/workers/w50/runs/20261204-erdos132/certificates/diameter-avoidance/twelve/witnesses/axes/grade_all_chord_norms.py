"""Verify all chart Gram comparisons at all roots of both defining polynomials."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time

ROOT = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
FIELDS = "69ef22a0fd36494ad8d2926ff01fa0ad5aa8d86c"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOADER = Path("research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
STANDARD = {"propext","Quot.sound","Classical.choice"}


def head(p):
    return subprocess.check_output(["git","-C",p,"rev-parse","HEAD"],text=True).strip()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    root=Path.cwd()
    axes=Path(__file__).resolve().parent
    out=root/"receipts"
    out.mkdir(exist_ok=True)
    build=Path(os.environ["RUNNER_TEMP"])/"all-chord-metric-ranks"
    build.mkdir(exist_ok=True)
    objects=out/"objects"
    objects.mkdir(exist_ok=True)
    assert head(root/"own")==os.environ["GITHUB_SHA"] and head(root/"fields")==FIELDS
    assert head(root/"native-loader")=="4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
    loader=root/"native-loader"/LOADER
    assert subprocess.check_output(["git","-C",root/"native-loader","hash-object",loader],
        text=True).strip()=="8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    api=runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean=api["toolchain"]()
    env=dict(os.environ,LEAN_PATH=str(build),PATH=str(lean.parent)+os.pathsep+os.environ["PATH"])
    version=subprocess.check_output([lean,"--version"],text=True,env=env).strip()
    assert KERNEL in version and "version 4.33.1" in version
    independent=runpy.run_path(str(axes/"audit_all_chord_norms.py"))["audit"]
    previous=json.loads((axes/"complete-chord-integer-norms.json").read_bytes())["charts"]
    for shape in ("hex","hept"):
        result=independent(shape)
        old=previous[shape]
        assert result["ordered_quadruples"]==old["all_ordered_quadruples"]==2401
        counts={",".join(map(str,v)):str(n) for v,n,k in result["rows"]}
        assert counts==dict(old["distinct_vectors_with_norm"])
        assert sum(k for v,n,k in result["rows"] if n==0)==old["zero_polynomial"]
    generate=runpy.run_path(str(axes/"render_all_chord_norms.py"))["render"]
    pages=generate(build)
    assert len(pages)==14
    fixed={"FourCoefficient":root/"fields"/ROOT/"finite/FourCoefficient.lean",
           "CappedSparseRows":axes.parent/"CappedSparseRows.lean"}
    for n in ["CappedAxisMasks","CappedDenominatorNorm","CappedFieldEvaluation",
              "CappedChordNorm","CappedChordNormFaithfulness"]:
        fixed[n]=axes/(n+".lean")
    for name,path in fixed.items():
        shutil.copyfile(path,build/(name+".lean"))
    source_ids=json.loads((axes/"all-chord-norm-sources.json").read_bytes())
    for name,digest in source_ids.items():
        source=(build/(name+".lean")).read_bytes().replace(b"\r\n",b"\n")
        actual=hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
        assert actual==digest,(name,actual,digest)
    manifest={"commit":head(root/"own"),"fields":FIELDS,"lean":version,"ordered_quadruples":4802,
              "source_blobs":source_ids,"modules":{}}
    reports=manifest["modules"]
    def save():
        (out/"receipt.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
    def check(n):
        src=build/(n+".lean")
        text=src.read_text(encoding="utf-8")
        deps=list(dict.fromkeys(re.findall(r"^(?:(?:public|meta) )*import (?:all )?(\w+)$",text,re.M)))
        row=reports[n]={"source_sha256":sha(src),"deps":deps}
        blocked=[d for d in deps if d!="Init" and not reports.get(d,{}).get("accepted")]
        if blocked:
            row["blocked"]=blocked
            save()
            return
        assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b",text),n
        shutil.copyfile(src,out/src.name)
        cmd=[str(lean),"-j1","-s","65536","-o",n+".olean",src.name]
        row.update(command=cmd,cwd=str(build))
        log=out/(n+".log")
        print("+",*cmd,flush=True)
        start=time.monotonic()
        with log.open("wb") as stream:
            proc=subprocess.run(cmd,cwd=build,env=env,stdout=stream,stderr=subprocess.STDOUT)
        data=log.read_text(encoding="utf-8",errors="replace")
        expected=re.findall(r"^#print axioms (\S+)",text,re.M)
        actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",data,re.M)
        axioms=set()
        for a in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",data):axioms.update(re.findall(r"[\w.]+",a))
        row.update(exit=proc.returncode,seconds=round(time.monotonic()-start,3),stdout_sha256=sha(log),
                   declarations=actual,axioms=sorted(axioms))
        row["accepted"]=(proc.returncode==0 and "warning:" not in data and expected==actual and not (axioms-STANDARD))
        print(data,flush=True)
        if row["accepted"]:
            row["objects"]={}
            for f in build.glob(n+".*"):
                if f.suffix==".lean":continue
                shutil.copyfile(f,objects/f.name)
                row["objects"][f.name]=sha(f)
        save()
    order=["FourCoefficient","CappedSparseRows","CappedAxisMasks","CappedDenominatorNorm",
           "CappedFieldEvaluation","CappedChordNorm",*pages,"CappedChordNormArchive","CappedChordNormFaithfulness"]
    assert len(order)==22 and set(order)==set(source_ids)
    for name in order:
        check(name)
    manifest["exit"]=int(any(not v.get("accepted") for v in reports.values()))
    save()
    sys.exit(manifest["exit"])

if __name__=="__main__":
    main()
