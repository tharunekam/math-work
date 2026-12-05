"""Check W50's original planar sources with stock native Windows Lean and pinned Mathlib."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

PACKET = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
SOURCE = {
    "budget": ("prior","incidence/IncidenceBudget"),
    "circle": ("prior","incidence/CircleIncidence"),
    "separate": ("prior","rings/SeparatedCircles"),
    "rings": ("prior","rings/TwoRingGeometry"),
    "pins": ("prior","incidence/PinnedIncidences"),
    "degree": ("evidence","incidence/DiameterDegree"),
    "popular": ("prior","finite/PopularCenterBudget"),
    "centers": ("prior","incidence/PopularCircumcenters"),
    "concentration": ("prior","incidence/CircumcenterConcentration"),
    "one_rare": ("evidence","incidence/OneRareConcentration"),
    "cap": ("evidence","incidence/SingleDistanceCodegrees"),
    "integer": ("evidence","incidence/SingleDistanceIntegerWedges"),
    "arithmetic": ("evidence","finite/CapCubeArithmetic"),
    "cube": ("evidence","incidence/SingleDistanceCube"),
    "scarce": ("prior","finite/ScarceColourCover"),
    "turan": ("evidence","finite/RareGraphTuran"),
    "palette": ("prior","finite/PaletteGraph"),
    "independent": ("prior","finite/IndependentDistanceClique"),
    "deficit": ("evidence","finite/IndependentPaletteDeficit"),
    "maximum": ("evidence","finite/IndependentPaletteCube"),
    "height": ("evidence","incidence/TemplateCircleBound"),
    "radii": ("evidence","incidence/TemplateCircleRadii"),
}
BASE = ["budget","circle","separate","rings","pins"]
GROUPS = {
    "arithmetic": ["arithmetic","turan"],
    "templates": ["budget","circle","height","radii"],
    "concentration": BASE+["degree","popular","centers","concentration","one_rare"],
    "palette": BASE+["cap","integer","arithmetic","cube","scarce","turan","palette","independent","deficit","maximum"],
}


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def checked_archive(root):
    bundle = root/"geometry"
    bundle.mkdir()
    with (root/"geometry.zip").open("wb") as f:
        subprocess.run(["gh","api","repos/tharunekam/math-work/actions/artifacts/15942204233/zip"],
                       stdout=f, check=True)
    if sha(root/"geometry.zip") != "72d2ea8c91c6f79ab6b4d4fa8e33aa19f3d3889b16bf76377946b8c8122cbd87":
        raise ValueError("original W50 geometry ZIP digest differs")
    with ZipFile(root/"geometry.zip") as archive:
        expected = archive.read("realized-geometry.tar.zst.sha256").decode().split()[0]
        packed = root/"realized-geometry.tar.zst"
        with archive.open(packed.name) as src, packed.open("wb") as dest:
            shutil.copyfileobj(src,dest)
    if sha(packed) != expected:
        raise ValueError("original W50 geometry tar digest differs")
    subprocess.run(["tar.exe","-xf",str(packed),"-C",str(bundle)],check=True)
    for line in (bundle/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split(maxsplit=1)
        name = name.removeprefix("*")
        parts = PurePosixPath(name)
        if parts.is_absolute() or ".." in parts.parts or sha(bundle/Path(*parts.parts)) != expected:
            raise ValueError("original W50 geometry source/object mismatch: "+name)
    return bundle


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    group = parser.parse_args().group
    sys.stdout.reconfigure(encoding="utf-8",errors="strict")
    root = Path(os.environ["GITHUB_WORKSPACE"])
    out = root/("checked-"+group)
    out.mkdir()
    env = os.environ.copy()
    paths = [str(out)]
    if group in ("concentration","palette"):
        paths.append(str(checked_archive(root)))
    paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    version = subprocess.check_output(["lean.exe","--version"],text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected native Lean")
    commit = subprocess.check_output(["git","-C",str(root/"evidence"),"rev-parse","HEAD"],text=True).strip()
    print("Source",commit,";",version,flush=True)
    audit = root/"evidence"/PACKET/"checks/audit_lean_log.py"
    verdicts={}
    for ident in GROUPS[group]:
        checkout, relative = SOURCE[ident]
        name = Path(relative).name
        origin = root/checkout/PACKET/(relative+".lean")
        source = out/(name+".lean")
        shutil.copyfile(origin,source)
        cmd = ["lean.exe","-j1","-o",name+".olean",source.name]
        print(sha(source),source.name,flush=True)
        print("+"," ".join(cmd),flush=True)
        result = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf-8-sig")
        print(output,end="",flush=True)
        log=out/(name+".log")
        log.write_text(output,encoding="utf-8")
        status=result.returncode
        if status == 0:
            check=subprocess.run([sys.executable,str(audit),str(source),str(log)],cwd=out,env=env,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(check.stdout.decode("utf-8-sig"),end="",flush=True)
            status=check.returncode
        verdicts[name]={"command":cmd,"source_sha256":sha(source),"exit":status,"stdout":output}
        if status == 0:
            verdicts[name]["object_sha256"]=sha(out/(name+".olean"))
        (out/"kernel.json").write_text(json.dumps({"commit":commit,"lean":version,"results":verdicts},indent=2)+"\n",encoding="utf-8")
    failed=[n for n,v in verdicts.items() if v["exit"]]
    if failed:
        raise SystemExit("Failed source or prerequisite: "+", ".join(failed))
    print("Native W50 group",group,"passed every Lean and axiom check; exit status 0",flush=True)


if __name__=="__main__":
    main()
