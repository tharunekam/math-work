"""Check the complete coordinate-chart exclusion using the official Lean core."""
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
    build=Path(os.environ["RUNNER_TEMP"])/"measured-observer-obstruction"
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
    subprocess.run([sys.executable,"-X","utf8",axes/"generate_coverage.py",build],check=True)
    selected=[json.loads(line) for line in (axes/"axis-certificates.jsonl").read_text().splitlines()]
    assert len(selected)==183
    leaves=[]
    for i in range(0,len(selected),8):
        name=f"AxisWitness{i//8:02d}"
        (build/(name+".lean")).write_bytes(render(name,selected[i:i+8],legacy).encode("utf-8"))
        leaves.append(name)
    assert len(leaves)==23
    pages=sorted(p.stem for p in build.glob("AxisCoverage*.lean"))
    assert len(pages)==185
    fixed={"FourCoefficient":root/"fields"/ROOT/"finite/FourCoefficient.lean"}
    for name in ["CappedSparseRows","CappedSparseCombination","CappedSparseClosed"]:
        fixed[name]=axes.parent/(name+".lean")
    for name in ["CappedAxisMasks","CappedAxisWords","CappedAxisPages","CappedAxisMaskProofs",
                 "CappedAxisWitnessArchive"]:
        fixed[name]=axes/(name+".lean")
    maskrows=sorted((axes/"masks").glob("MaskRow*.lean"))
    assert len(maskrows)==36
    for f in maskrows:shutil.copyfile(f,build/f.name)
    for n,p in fixed.items():shutil.copyfile(p,build/(n+".lean"))
    extra_names=["CappedFiniteObserverCertificate","ObserverChordPolynomial","ObserverChordScale","CappedMeasuredObserverCertificate","CappedDenominatorNorm","CappedFieldEvaluation","CappedScalarQuadratic","CappedNormPage0","CappedNormPage1","CappedNormPage2","CappedNonsingularWitnesses","CappedScalarTargets","CappedScalarReject","CappedRepresentativeObstruction","ObserverGramRows","CappedChordNorm","CappedChordNormFaithfulness","CappedMeasuredObserverObstruction","CappedPhysicalClosure","CappedRowValues",
           "CappedPhysicalRelabel","CappedScalarPhysicalRows","CappedCoordinateChartExclusion"]
    for name in extra_names:
        shutil.copyfile(axes/(name+".lean"),build/(name+".lean"))
    norm_pages=runpy.run_path(str(axes/"render_all_chord_norms.py"))["render"](build)
    source_ids=json.loads((axes/"measured-obstruction-sources.json").read_bytes())
    assert len(source_ids)==292
    for name,wanted in source_ids.items():
        raw=(build/(name+".lean")).read_bytes().replace(b"\r\n",b"\n")
        actual=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        assert actual==wanted,(name,actual,wanted)
    restore=runpy.run_path(str(axes/"grade_reflected_observers.py"))["restore_objects"]
    caches=[]
    known=[(48011349991,"6fbe6965928e2db04a1d03c8437e8d4af09bc8ce","w50-packed-observer-archives"),
           (48009492935,"31c0b2f53b2991d8941772dbed2c6079d2e77d60","w50-packed-observer-archives"),
           (48003785172,"f315e8407e8b04f071acc1c719d55f29757ae564","w50-packed-observer-archives"),
           (48020086384,"e3cb5eaa894da2a7241c1a3a5e23dc23124dc3a5","w50-integral-observer-obstruction"),
           (48020838450,"5e8ae51344a1a1a547af6b3cd3cf9f052dbfb6b3","w50-all-chord-ranks")]
    for run,commit,stem in known:
        name=f"{stem}-{run}"
        folder=out.parent/f"verified-objects-{run}"
        query=subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/runs/{run}/artifacts"],
                             capture_output=True,text=True)
        if query.returncode or not any(a["name"]==name and not a["expired"]
                    for a in json.loads(query.stdout).get("artifacts",[])):
            continue
        result=subprocess.run(["gh","run","download",str(run),"--repo","tharunekam/math-work",
                               "--name",name,"--dir",str(folder)])
        if result.returncode or not (folder/"receipt.json").is_file():
            continue
        cache=json.loads((folder/"receipt.json").read_bytes())
        if cache.get("lean")==version and cache.get("commit")==commit:
            caches.append((run,folder,cache.get("modules",{})))
    manifest={"source_blobs":source_ids,"cache_runs":[r for r,_,_ in caches],"commit":head(root/"own"),"fields":FIELDS,"lean":version,
              "raw_words":94509,"residual_words":183,"field_comparisons":666,
              "certificates_sha256":sha(axes/"axis-certificates.jsonl"),"modules":{}}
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
        for run,folder,cache in caches:
            old=cache.get(n,{})
            if not old.get("accepted") or old.get("source_sha256")!=row["source_sha256"]:
                continue
            if any(cache.get(d,{}).get("objects",{}).get(d+".olean")!=reports[d].get("objects",{}).get(d+".olean")
                   for d in deps if d in reports):
                continue
            files=old.get("objects",{})
            if not restore(folder,build,n,files):
                continue
            for path in files:
                shutil.copyfile(build/path,objects/path)
            row.update(accepted=True,from_run=run,objects=files,declarations=old.get("declarations",[]),
                       axioms=old.get("axioms",[]))
            save()
            return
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
    order=["FourCoefficient","CappedSparseRows","CappedAxisMasks","CappedAxisWords","CappedAxisPages",
           "CappedSparseCombination","CappedSparseClosed",*leaves,"CappedAxisWitnessArchive",
           *pages,"CappedAxisCoverage",*[f.stem for f in maskrows],"CappedAxisMaskProofs",
           "CappedFiniteObserverCertificate","ObserverChordPolynomial","ObserverChordScale",
           "CappedMeasuredObserverCertificate","CappedDenominatorNorm","CappedFieldEvaluation",
           "CappedScalarQuadratic","CappedNormPage0","CappedNormPage1","CappedNormPage2",
           "CappedNonsingularWitnesses","CappedScalarTargets","CappedScalarReject",
           "CappedRepresentativeObstruction","ObserverGramRows","CappedChordNorm",*norm_pages,
           "CappedChordNormArchive","CappedChordNormFaithfulness","CappedMeasuredObserverObstruction","CappedPhysicalClosure","CappedRowValues",
           "CappedPhysicalRelabel","CappedScalarPhysicalRows","CappedCoordinateChartExclusion"]
    assert set(order)==set(source_ids) and len(order)==len(source_ids)
    for n in order:
        check(n)
    manifest["exit"]=int(any(not v.get("accepted") for v in reports.values()))
    save()
    sys.exit(manifest["exit"])

if __name__=="__main__":
    main()
