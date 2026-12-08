"""Kernel-check the restricted graph join, then compile and audit the standalone file."""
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
formal = root / "formal"
result = root / "result"
result.mkdir(exist_ok=True)
pins = json.loads((area.parent / "checker/inputs.json").read_bytes())
exports = ["W402.suffice_two_nonadjacent_upto", "W402.LongestPath.Fixed.bounded_two_defects_upto_wire",
           "W402.LongestPath.Fixed.up_to_twelve", "W402.LongestPath.Fixed.four_or_eight"]


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()


def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()


def run_native(label, args, cwd, env, limit):
    started = time.monotonic()
    try:
        proc = subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=limit)
        code, stdout, stderr = proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as error:
        code, stdout, stderr = 124, error.stdout or b"", error.stderr or b""
    (result / (label + ".stdout")).write_bytes(stdout)
    (result / (label + ".stderr")).write_bytes(stderr)
    print(stdout.decode(errors="replace"), stderr.decode(errors="replace"), flush=True)
    record = {"command": args, "cwd": str(cwd), "exit": code, "elapsed": round(time.monotonic()-started,3),
              "worker_commit": os.environ["GITHUB_SHA"], "lean": version, "mathlib": pins["mathlib"]}
    (result / (label + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    if code != 0 or stderr:
        raise ValueError(label + " did not pass")
    return record, stdout


loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
if git(root / "native-loader", "hash-object", str(loader)) != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
    raise ValueError("unexpected native bootstrap")
api = runpy.run_path(str(loader))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
lake = lean.parent / "lake.exe"
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
version = subprocess.check_output([lean, "--version"], text=True).strip()
if pins["kernel"] not in version or git(formal, "rev-parse", "HEAD") != pins["formal"]:
    raise ValueError("unexpected Lean or formal-conjectures")
with (result / "cache.log").open("wb") as log:
    subprocess.run([lake, "exe", "cache", "get"], cwd=formal, stdout=log, stderr=subprocess.STDOUT, check=True)
if git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != pins["mathlib"]:
    raise ValueError("unexpected Mathlib")
raw_path = subprocess.check_output([lake, "env", sys.executable, "-c",
    "import os; print(os.environ.get('LEAN_PATH', ''))"], cwd=formal, text=True).strip()
library_paths = os.pathsep.join(str((formal / Path(p)).resolve()) for p in raw_path.split(os.pathsep) if p)
mode = sys.argv[1]
if mode == "join":
    module = "JoinTwelve"
    source_sha = "4951cbd0ddc178ed036d18519ac812af94372c07bc79733b75e7064395f8c783"
elif mode == "standalone":
    module = "BoundedTwelve"
    source_sha = "b1902cb3cd62ba9aee9e35f26d5f651f64942da3603147c564bfac3a9a08e5d2"
elif mode in ("lift", "component-join", "component-standalone"):
    area = area.parent / "component-cycles"
    selections = {
        "lift": ("ComponentLift", "c4c907cc4c296d7ce0772323e416b5686714ea8e2d2cf97366d547b787edea92"),
        "component-join": ("JoinComponents", "a1fc71544ad7a8b7ffedd7e153100292a5081e0fb70262f460c93b93f43ec8ed"),
        "component-standalone": ("BoundedComponents", "7980e07b5394f7bd2be80c49b5e55ae6acbde64698b78c800601e97feb9eaf34"),
    }
    module, source_sha = selections[mode]
    component_exports = ["W402.Components.closed_part", "W402.Components.disconnected_lift",
                         "W402.Components.cut_edge_lift"]
    if mode == "lift":
        exports = component_exports
    else:
        exports += component_exports + ["W402.Components.disconnected_twenty_five", "W402.Components.cut_edge_twenty_five"]
else:
    raise ValueError("unknown graph verification mode")
build = result / mode
build.mkdir(exist_ok=True)
if mode in ("join", "component-join"):
    original = root / "accepted-graph-packets.zip"
    with original.open("wb") as target:
        subprocess.run(["gh","api","repos/tharunekam/math-work/actions/artifacts/16143146353/zip"],
                       check=True,stdout=target)
    if hash_file(original) != "cacb26cfa390eeb31e091b7cae674567356d0ba193e235cb3bb0d19ff6ad71e2":
        raise ValueError("unexpected accepted packet archive")
    with ZipFile(original) as packet:
        for name in ["PackedHelpers"] + [f"P{n:02d}" for n in range(3,13)]:
            obj = packet.read(f"packets/{name}.olean")
            record = json.loads(packet.read(f"packets/{name}.json"))
            if not record["passed"] or record["commit"] != "d57ca9d8f403053b9d779d8d6053441bf3ccc69e" or sha256(obj).hexdigest() != record["object"]:
                raise ValueError("invalid archived kernel object " + name)
            (build / (name+".olean")).write_bytes(obj)
            for suffix in (".olean.private", ".olean.server", ".ir"):
                member = "packets/" + name + suffix
                if member in packet.namelist():
                    (build / (name + suffix)).write_bytes(packet.read(member))
source = area / (module + ".lean")
if hash_file(source) != source_sha:
    raise ValueError("unexpected mathematical source")
shutil.copyfile(source,build/source.name)
env = dict(os.environ, LEAN_PATH=str(build)+os.pathsep+library_paths)
obj = build / (module+".olean")
compile_args=[str(lean),"-j1","-DwarningAsError=true","-o",obj.name,source.name]
record, output=run_native(mode+"-compile",compile_args,build,env,1500)
if output:
    raise ValueError("exact mathematical source produced a diagnostic")
audit=build/"AxiomReport.lean"
audit.write_text("import "+module+"\n"+"".join("#print axioms "+name+"\n" for name in exports),encoding="utf-8")
audit_args=[str(lean),"-j1","-DwarningAsError=true",audit.name]
checked,stdout=run_native(mode+"-audit",audit_args,build,env,120)
record.update(source_sha256=source_sha, object_sha256=hash_file(obj), axioms={
    name:api["axioms"](stdout.decode(),name) for name in exports}, audited=checked, passed=True)
(result / (mode+"-verified.json")).write_text(json.dumps(record,indent=2)+"\n")
print("VERIFIED",json.dumps(record),flush=True)
