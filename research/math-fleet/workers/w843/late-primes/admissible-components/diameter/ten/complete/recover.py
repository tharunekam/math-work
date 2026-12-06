"""Join the independently accepted width-ten upper and lower certificates with the original Lean kernel."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
DIAMETER = HERE.parent.parent
BUILD = Path("objects").resolve()
OUT = Path("sharp-diameter").resolve()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UPPER_ARCHIVE = (47682621918, 16010855652, 48310627, "7031eca3f2e6bcb3e8d2fccfc21cd609675b4fb846e13b62cb669cbf6fca0f6e",
                 "43ae42a525e651c52dd86ce12b1b77f0667e6038")
LOWER_ARCHIVE = (47671769946, 16007887726, 983953, "b3eba4705afec2fd15e56a26cdc8ce39a9295ddb6d070d8b2279bf120aa3cdd3",
                 "23c614902561dd5bc9a6d2013eb91f66dee6caa6")


def digest(data):
    return sha256(data).hexdigest()


def archive(spec):
    run, aid, size, sha, head = spec
    api = "repos/tharunekam/math-work/actions/artifacts/" + str(aid)
    meta = json.loads(subprocess.check_output(["gh", "api", api]))
    if (meta["workflow_run"]["id"],meta["workflow_run"]["head_sha"],meta["size_in_bytes"],meta["digest"]) != (run,head,size,"sha256:"+sha):
        raise ValueError("original archive metadata differs")
    raw = subprocess.check_output(["gh","api",api+"/zip"])
    if digest(raw) != sha or len(raw) != size:
        raise ValueError("original archive differs")
    z = ZipFile(BytesIO(raw))
    if z.testzip() is not None:
        raise ValueError("archive CRC failed")
    return z


def restore(z, candidates, name, expected):
    choices = [p for p in candidates if p in z.namelist()]
    if not choices:
        raise ValueError("missing archived object " + name)
    data = z.read(choices[0])
    if digest(data) != expected or any(z.read(p) != data for p in choices[1:]):
        raise ValueError("archived object differs: " + name)
    (BUILD/name).write_bytes(data)


def main():
    BUILD.mkdir()
    OUT.mkdir()
    lean = Path(sys.argv[1]).resolve()
    version = subprocess.check_output([lean, "--version"],text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("wrong compiler")
    upper = archive(UPPER_ARCHIVE)
    original = json.loads(upper.read("kernel.json"))
    if original["worker"] != UPPER_ARCHIVE[4] or original["complete"]:
        raise ValueError("unexpected original run")
    upper_sources = original["restored"]
    root = upper_sources["Case10Normalized"]
    if set(root["axioms"]) != {"Fleet687.Component.Case10.upper_in_normalized_period"}:
        raise ValueError("normalized upper export differs")
    imports = {}
    for name,row in upper_sources.items():
        if any(set(v)-ALLOWED for v in row["axioms"].values()):
            raise ValueError("unexpected upper prerequisite axiom")
        for obj,sha in row["objects"].items():
            if obj != Path(obj).name or not obj.startswith(name+".olean"):
                raise ValueError("unrecognized upper dependency")
            restore(upper,["sources/"+obj,"objects/"+obj],obj,sha)
            imports[obj]=sha
    previous = original["modules"]["Case10Upper"]
    prior_lean = (HERE.parent / "Case10Upper.lean").read_bytes()
    if (not previous["accepted"] or previous["exit"] != 0 or previous["source_sha256"] != digest(prior_lean)
            or previous["source_sha256"] != "4e19198cc5c43984ea0628398503188990c39b519c6272b1fd438fae7c31df30"
            or set(previous["axioms"]["Fleet687.Component.Case10.upper"])-ALLOWED):
        raise ValueError("upper theorem provenance differs")
    for name,sha in previous["objects"].items():
        restore(upper,["sources/"+name,"objects/"+name],name,sha)
        imports[name]=sha

    lower = archive(LOWER_ARCHIVE)
    lower_objects = json.loads(lower.read("kernel.json"))
    accepted_ledger = json.loads((DIAMETER/"witness-join/local-verified/kernel.json").read_bytes())
    accepted = accepted_ledger["cases"]["10"]
    if lower_objects["worker"] != LOWER_ARCHIVE[4] or not accepted["complete"]:
        raise ValueError("lower witness provenance differs")
    for name,row in accepted["reused_modules"].items():
        old = lower_objects["modules"][name]
        if not old["accepted"] or old["exit"] != 0 or old["source_sha256"] != row["source_sha256"]:
            raise ValueError("lower source differs " + name)
        if digest(lower.read("sources/"+name+".lean")) != old["source_sha256"]:
            raise ValueError("lower source bytes differ")
        if name == "Component" and upper_sources[name]["source_sha256"] != old["source_sha256"]:
            raise ValueError("upper and lower use different component semantics")
        for obj,sha in row["objects"].items():
            restore(lower,["sources/"+obj],obj,sha)
            imports[obj]=sha

    final_witness = DIAMETER/"witness-join/local-verified/Case10Witness"
    data=(final_witness/"Case10Witness.olean").read_bytes()
    if (digest(data) != accepted["object_sha256"]
            or digest((final_witness/"Case10Witness.lean").read_bytes()) != accepted["source_sha256"]
            or accepted["object_sha256"] != "41e7d286b96f1c93bca3ba1c9cc36a9292c4b31ebac0c8187381b0418ae20fb8"):
        raise ValueError("checked final witness differs")
    (BUILD/"Case10Witness.olean").write_bytes(data)
    imports["Case10Witness.olean"]=digest(data)
    source=(HERE.parent/"Case10Sharp.lean").read_bytes()
    if digest(source) != "868be414aefc307ec537eb464ff4d79bc4694551d6262ead60e57ac3109ba98d":
        raise ValueError("sharp theorem differs")
    (BUILD/"Case10Sharp.lean").write_bytes(source)
    command=[str(lean),"-j1","-DwarningAsError=true","-o","Case10Sharp.olean","Case10Sharp.lean"]
    start=time.monotonic()
    result=subprocess.run(command,cwd=BUILD,env=dict(os.environ,LEAN_PATH=str(BUILD)),capture_output=True)
    out=result.stdout.decode()
    (OUT/"stdout.log").write_bytes(result.stdout)
    (OUT/"stderr.log").write_bytes(result.stderr)
    (OUT/"Case10Sharp.lean").write_bytes(source)
    accepted=(result.returncode==0 and not result.stderr and re.fullmatch(
        r"'Fleet687\.Component\.Case10\.sharpDiameter' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]\s*",out) is not None)
    report={"worker":os.environ["GITHUB_SHA"],"strictly_accepted":accepted,"command":command,
        "kernel":version,"compiler_sha256":digest(lean.read_bytes()),"source_sha256":digest(source),"upper_archive":UPPER_ARCHIVE,
        "lower_archive":LOWER_ARCHIVE,"imports":imports,"exit":result.returncode,"seconds":round(time.monotonic()-start,3),
        "stdout":out,"stderr":result.stderr.decode()}
    if accepted:
        object_data=(BUILD/"Case10Sharp.olean").read_bytes()
        report["object_sha256"]=digest(object_data)
        (OUT/"Case10Sharp.olean").write_bytes(object_data)
    (OUT/"kernel.json").write_text(json.dumps(report,indent=2)+"\n")
    print(out,flush=True)
    if not accepted:
        raise RuntimeError("sharp diameter failed to verify")


if __name__=="__main__":
    main()
