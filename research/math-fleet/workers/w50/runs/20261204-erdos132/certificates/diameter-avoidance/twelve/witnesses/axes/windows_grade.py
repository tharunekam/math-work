"""Run the real circle lemma and the finite observer certificates with the official Windows release."""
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
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOADER = Path("research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    base = Path.cwd()
    trees = {key: (base / key).resolve() for key in ("own", "native-loader", "fields", "formal")}
    finite = trees["fields"] / ROOT / "finite"
    formal = trees["formal"]
    axes = Path(__file__).resolve().parent
    result = base / "results"
    result.mkdir(exist_ok=True)
    build = Path(os.environ["RUNNER_TEMP"]) / "axis-observer-kernel"
    build.mkdir(exist_ok=True)
    output = result / "receipt.json"
    commits = {k: git(v, "rev-parse", "HEAD") for k,v in trees.items()}
    assert commits == {"own":os.environ["GITHUB_SHA"], "fields":FIELDS, "formal":FORMAL,
                       "native-loader":"4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"}
    loader = trees["native-loader"] / LOADER
    assert git(trees["native-loader"], "hash-object", str(loader)) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    api = runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    assert KERNEL in version and "version 4.33.1" in version
    with (result / "cache.log").open("wb") as log:
        subprocess.run([lean.parent / "lake.exe","exe","cache","get"],cwd=formal,
                       stdout=log,stderr=subprocess.STDOUT,check=True)
    packages = formal / ".lake/packages"
    assert git(packages/"mathlib","rev-parse","HEAD") == MATHLIB
    paths = [formal/".lake/build/lib/lean",*sorted(packages.glob("*/.lake/build/lib/lean"))]
    bins = [str(p) for p in packages.glob("*/.lake/build/bin")]
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),*map(str,paths)]),
               PATH=os.pathsep.join([os.environ["PATH"],*bins]))
    manifest = {"commits":commits,"lean":version,"mathlib":MATHLIB,"windows_release":api["ASSET"],
                "results":{}}
    modules = manifest["results"]
    def save():
        output.write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
    def module(name, data, after=(), timeout=1800):
        if any(modules[d].get("exit") != 0 or modules[d].get("error") for d in after):
            modules[name] = {"skipped_dependencies":list(after)}
            save()
            return
        if isinstance(data, Path): data=data.read_bytes()
        if isinstance(data, str): data=data.encode("utf-8")
        assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b",data),name
        (build/(name+".lean")).write_bytes(data)
        (result/(name+".lean")).write_bytes(data)
        cmd = [str(lean),"-j1","-s","65536","-o",name+".olean",name+".lean"]
        report = modules[name] = {"command":cmd,"cwd":str(build),"source_sha256":digest(data)}
        print("+",*cmd,flush=True)
        start = time.monotonic()
        logpath = result/(name+".log")
        with logpath.open("wb") as log:
            try:
                report["exit"] = subprocess.run(cmd,cwd=build,env=env,stdout=log,
                    stderr=subprocess.STDOUT,timeout=timeout).returncode
            except subprocess.TimeoutExpired:
                report.update(exit=None,error="timeout",timeout=timeout)
        text = logpath.read_bytes()
        report.update(seconds=round(time.monotonic()-start,3),stdout_sha256=digest(text))
        print(text.decode("utf-8",errors="replace"),flush=True)
        expected = re.findall(r"^#print axioms (\S+)",data.decode("utf-8"),re.M)
        received = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",
                             text.decode("utf-8",errors="replace"),re.M)
        if b"warning:" in text or b"sorryAx" in text or expected != received:
            report["error"]="warning, placeholder, or missing audited theorem"
        for axioms in re.findall(rb"depends on axioms:\s*\[([^\]]*)\]",text):
            if set(re.findall(r"[\w.]+",axioms.decode("utf-8"))) - ALLOWED:
                report["error"]="unexpected axiom"
        if report["exit"] == 0:
            report["olean_sha256"]=digest((build/(name+".olean")).read_bytes())
        save()

    module("PlanarGram",finite/"PlanarGram.lean")
    module("ObserverChordCriterion",axes/"ObserverChordCriterion.lean",["PlanarGram"])
    module("FourCoefficient",finite/"FourCoefficient.lean")
    module("CappedSparseRows",axes.parent/"CappedSparseRows.lean",["FourCoefficient"])
    module("CappedSparseCombination",axes.parent/"CappedSparseCombination.lean",["CappedSparseRows"])
    module("CappedAxisMasks",axes/"CappedAxisMasks.lean",["CappedSparseRows"])
    module("CappedAxisWords",axes/"CappedAxisWords.lean",["CappedAxisMasks"])
    module("CappedAxisPages",axes/"CappedAxisPages.lean",["CappedAxisWords"])
    sys.path.insert(0,str(axes.parent))
    from check_lean_witnesses import render
    from circular_hints import classify
    data=axes.parent/"sparse-star-certificates.jsonl"
    assert digest(data.read_bytes())=="6ab13e522c8512e27d27aa0a5691ef1e400f3d5222d0f58c56f64dc673020459"
    full=[json.loads(line) for line in data.read_text().splitlines()]
    bank=(axes.parent.parent/"CappedStarBank.lean").read_text()
    subsets=[classify(bank,full,kind)[1] for kind in ("hex","hept")]
    selected=[*subsets[0],*subsets[1]]
    assert [len(v) for v in subsets]==[87,96]
    assert selected==[json.loads(line) for line in (axes/"axis-certificates.jsonl").read_text().splitlines()]
    for i in range(0,len(selected),8):
        name=f"AxisWitness{i//8:02d}"
        module(name,render(name,selected[i:i+8]),["CappedSparseRows"])
    module("CappedAxisMaskProofs",axes/"CappedAxisMaskProofs.lean",["CappedAxisMasks"])
    manifest["exit"]=int(any(v.get("exit")!=0 or v.get("error") for v in modules.values()))
    save()
    sys.exit(manifest["exit"])

if __name__=="__main__":
    main()
