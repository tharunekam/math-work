"""Compile each graph inference against a literal board, then check the complete order-13 theorem."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile

root = Path.cwd()
area = Path(__file__).resolve().parent
result = root / "result"
build = result / "local-modules"
formal = root / "formal"
pins = json.loads((area.parent / "checker/inputs.json").read_bytes())
manifest = json.loads((area / "manifest.json").read_bytes())
witness_area = area.parent / "chord-witnesses"
use_witness = sys.argv[2:] == ["witness"]
witness_sources = json.loads((witness_area / "manifest.json").read_bytes())["proofs"] if use_witness else {}
result.mkdir(exist_ok=True)
build.mkdir(exist_ok=True)

def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def save(name, fields):
    (result / (name + ".json")).write_text(json.dumps(fields, indent=2) + "\n", encoding="utf-8")

loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
if git(root / "native-loader", "hash-object", str(loader)) != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
    raise ValueError("unexpected toolchain bootstrap")
api = runpy.run_path(str(loader))

def setup():
    if git(formal, "rev-parse", "HEAD") != pins["formal"]:
        raise ValueError("unexpected formal-conjectures revision")
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    lake = lean.parent / "lake.exe"
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if pins["kernel"] not in version:
        raise ValueError("unexpected Lean")
    with (result / "cache.log").open("wb") as log:
        subprocess.run([lake,"exe","cache","get"],cwd=formal,stdout=log,stderr=subprocess.STDOUT,check=True)
    if git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != pins["mathlib"]:
        raise ValueError("unexpected Mathlib")
    raw = subprocess.check_output([lake,"env",sys.executable,"-c",
        "import os; print(os.environ.get('LEAN_PATH',''))"], cwd=formal,text=True).strip()
    paths = [str((formal / Path(p)).resolve()) for p in raw.split(os.pathsep) if p]
    save("environment", {"lean": str(lean), "version": version, "paths": paths, "mathlib": pins["mathlib"]})
    archive = result / "accepted.zip"
    with archive.open("wb") as target:
        subprocess.run(["gh","api","repos/tharunekam/math-work/actions/artifacts/16143146353/zip"],
                       stdout=target,check=True)
    if digest(archive) != "cacb26cfa390eeb31e091b7cae674567356d0ba193e235cb3bb0d19ff6ad71e2":
        raise ValueError("unexpected archive digest")
    with ZipFile(archive) as source:
        for module in ["PackedHelpers"] + [f"P{n:02}" for n in range(3,13)]:
            item = json.loads(source.read(f"packets/{module}.json"))
            obj = source.read(f"packets/{module}.olean")
            if not item["passed"] or item["commit"] != "d57ca9d8f403053b9d779d8d6053441bf3ccc69e" or sha256(obj).hexdigest() != item["object"]:
                raise ValueError("uncertified dependency " + module)
            (build / (module+".olean")).write_bytes(obj)
            for suffix in [".olean.private",".olean.server",".ir"]:
                member = "packets/" + module + suffix
                if member in source.namelist():
                    (build / (module+suffix)).write_bytes(source.read(member))

prefix = "W402.LongestPath.Fixed."
local = prefix + "LocalCertificate."
exports = {
    "LocalRules": [local+"split",local+"copy"],
    "Local03": [local+"Order03.root_excluded"],
    "WitnessRoutes": [local+"WitnessRoutes.veto_sound", local+"WitnessRoutes.vetoMask_sound",
                      local+"WitnessRoutes.split"],
    "Witness03": [local+"WitnessOrder03.root_excluded"],
    "Witness13": [local+"WitnessOrder13.root_excluded"],
    "JoinThirteenWitness": [prefix+"bounded_two_defects_upto_local",prefix+"up_to_thirteen",prefix+"four_or_eight_thirteen"],
    "BoundedThirteenWitness": [local+"WitnessOrder13.root_excluded",prefix+"up_to_thirteen",prefix+"four_or_eight_thirteen"],
    "Local13": [local+"Order13.root_excluded"],
    "JoinTwelve": [prefix+"four_or_eight"],
    "JoinThirteen": [prefix+"bounded_two_defects_upto_local",prefix+"up_to_thirteen",prefix+"four_or_eight_thirteen"],
    "BoundedThirteen": [local+"Order13.root_excluded",prefix+"up_to_thirteen",prefix+"four_or_eight_thirteen"],
}

def compile_module(name):
    platform = json.loads((result / "environment.json").read_bytes())
    lean = platform["lean"]
    cwd = (result / "fresh") if name in ("BoundedThirteen","BoundedThirteenWitness") else build
    cwd.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(cwd)]+platform["paths"]))
    env["PATH"] = str(Path(lean).parent)+os.pathsep+env["PATH"]
    path = area / (name+".lean")
    if name == "JoinTwelve":
        path = area.parent / "order-twelve/JoinTwelve.lean"
        checksum = "4951cbd0ddc178ed036d18519ac812af94372c07bc79733b75e7064395f8c783"
    elif name in witness_sources:
        path = witness_area / (name+".lean")
        checksum = witness_sources[name]["sha256"]
    else:
        spec = manifest["proofs"][name]
        path = area / spec.get("file", name+".lean")
        checksum = spec["sha256"]
    if digest(path) != checksum:
        raise ValueError("unexpected source " + name)
    shutil.copyfile(path,cwd/(name+".lean"))
    def execute(label, args, limit):
        started = time.monotonic()
        try:
            task = subprocess.run(args,cwd=cwd,env=env,capture_output=True,timeout=limit)
            code, out, err = task.returncode, task.stdout, task.stderr
        except subprocess.TimeoutExpired as exc:
            code,out,err = 124,exc.stdout or b"",exc.stderr or b""
        (result/(label+".stdout")).write_bytes(out)
        (result/(label+".stderr")).write_bytes(err)
        record = {"command":args,"cwd":str(cwd),"exit":code,"seconds":round(time.monotonic()-started,3),
                  "lean":platform["version"],"mathlib":pins["mathlib"],"worker_commit":os.environ["GITHUB_SHA"],
                  "source_sha256":checksum,"module":name}
        save(label,record)
        print(json.dumps(record),out.decode(errors="replace"),err.decode(errors="replace"),flush=True)
        if code or err:
            raise ValueError(label + " did not pass")
        return record,out
    obj = cwd/(name+".olean")
    record,out = execute(name+"-compile",[lean,"-j1","-DwarningAsError=true","-o",obj.name,name+".lean"],1800)
    if out:
        raise ValueError("native compiler reported a diagnostic")
    audit = cwd/"AuditLocal.lean"
    audit.write_text("import "+name+"\n"+"".join("#print axioms "+n+"\n" for n in exports[name]),encoding="utf-8")
    audit_record,lines = execute(name+"-audit",[lean,"-j1","-DwarningAsError=true",audit.name],180)
    record.update(passed=True,object_sha256=digest(obj),audit=audit_record,
                  axioms={n:api["axioms"](lines.decode(),n) for n in exports[name]})
    save(name+"-verified",record)
    print("VERIFIED",json.dumps(record),flush=True)

mode = sys.argv[1]
if mode == "setup":
    setup()
else:
    if use_witness:
        stages = {"small":["LocalRules","WitnessRoutes","Witness03"],"thirteen":["Witness13"],
                  "join":["JoinTwelve","JoinThirteenWitness"],"standalone":["BoundedThirteenWitness"]}
    else:
        stages = {"small":["LocalRules","Local03"],"thirteen":["Local13"],
                  "join":["JoinTwelve","JoinThirteen"],"standalone":["BoundedThirteen"]}
    for module in stages[mode]:
        compile_module(module)
