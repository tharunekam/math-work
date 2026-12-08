"""Check the integral norm and thirteen-row obstruction for all 183 residual representatives."""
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
    build=Path(os.environ["RUNNER_TEMP"])/"integral-observer-norms"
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
    sys.path.insert(0,str(axes.parent))
    import check_lean_witnesses as legacy
    helper=axes/"render_checked_witnesses.py"
    assert subprocess.check_output(["git","-C",root/"own","hash-object",helper],text=True).strip()=="6e2a8bb93303a7f9100e07735d542e8c2bd16061"
    render=runpy.run_path(str(helper))["render_selected_page"]
    sourcebank=axes.parent/"sparse-star-certificates.jsonl"
    assert sha(sourcebank)=="6ab13e522c8512e27d27aa0a5691ef1e400f3d5222d0f58c56f64dc673020459"
    selected=[json.loads(line) for line in (axes/"axis-certificates.jsonl").read_text().splitlines()]
    assert len(selected)==183
    leaves=[]
    for i in range(0,len(selected),8):
        name=f"AxisWitness{i//8:02d}"
        (build/(name+".lean")).write_bytes(render(name,selected[i:i+8],legacy).encode("utf-8"))
        leaves.append(name)
    assert len(leaves)==23
    fixed={"FourCoefficient":root/"fields"/ROOT/"finite/FourCoefficient.lean"}
    for name in ["CappedSparseRows","CappedSparseCombination","CappedSparseClosed"]:
        fixed[name]=axes.parent/(name+".lean")
    supplementary=["CappedDenominatorNorm","CappedFieldEvaluation","CappedScalarQuadratic","CappedNormPage0","CappedNormPage1","CappedNormPage2","CappedNonsingularWitnesses","CappedScalarTargets","CappedScalarReject","CappedRepresentativeObstruction"]
    for name in ["CappedAxisMasks","CappedAxisWords",*supplementary]:
        fixed[name]=axes/(name+".lean")
    for name,path in fixed.items():
        shutil.copyfile(path,build/(name+".lean"))
    source_ids=json.loads((axes/"integral-observer-sources.json").read_bytes())
    for name,digest in source_ids.items():
        source=(build/(name+".lean")).read_bytes().replace(b"\r\n",b"\n")
        actual=hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
        assert actual==digest,(name,digest,actual)
    manifest={"commit":head(root/"own"),"fields":FIELDS,"lean":version,"residual_words":183,
              "certificates_sha256":sha(axes/"axis-certificates.jsonl"),"source_blobs":source_ids,"modules":{}}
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
    order=["FourCoefficient","CappedSparseRows","CappedAxisMasks","CappedAxisWords",
           "CappedSparseCombination","CappedSparseClosed",*leaves,*supplementary]
    assert len(order)==39 and set(order)==set(source_ids)
    for name in order:
        check(name)
    manifest["exit"]=int(any(not v.get("accepted") for v in reports.values()))
    save()
    sys.exit(manifest["exit"])

if __name__=="__main__":
    main()
