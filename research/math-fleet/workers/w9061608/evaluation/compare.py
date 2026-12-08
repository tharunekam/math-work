"""Compare two proof-producing evaluations on the original finite graph equations."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time
from zipfile import ZipFile

root = Path.cwd()
work = Path(__file__).resolve().parent.parent
result = root / "result"
result.mkdir(exist_ok=True)
formal = root / "formal"
original = root / "original-packets.zip"
artifact = 16143146353
artifact_sha = "cacb26cfa390eeb31e091b7cae674567356d0ba193e235cb3bb0d19ff6ad71e2"
repo = "tharunekam/math-work"
base = "d57ca9d8f403053b9d779d8d6053441bf3ccc69e"
contract = json.loads((work / "verification/repaired-finite-orders.json").read_bytes())
expected = {r["order"]: r for r in contract["orders"]}
if contract["worker_commit"] != base or contract["raw_artifact"]["sha256"] != artifact_sha:
    raise ValueError("unexpected previous numerical proof run")


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()


def digest(data):
    return sha256(data).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def archive_receipts():
    with original.open("wb") as target:
        subprocess.run(["gh", "api", f"repos/{repo}/actions/artifacts/{artifact}/zip"],
                       check=True, stdout=target)
    if digest(original.read_bytes()) != artifact_sha:
        raise ValueError("unexpected original archive digest")
    originals = result / "original-receipts"
    originals.mkdir(exist_ok=True)
    names = ["PackedHelpers"] + [f"P{n:02d}" for n in range(3, 22)]
    with ZipFile(original) as source:
        for name in names:
            receipt = json.loads(source.read("packets/" + name + ".json"))
            if receipt["commit"] != base:
                raise ValueError("receipt head differs")
            if name != "PackedHelpers":
                prior = expected[int(name[1:])]
                if receipt["source"] != prior["module_sha256"] or receipt["exit"] != prior["exit"]:
                    raise ValueError("prior byte hash or native exit status differs for " + name)
            save(originals / (name + ".json"), receipt)
            for ext in ("stdout", "stderr"):
                (originals / (name + "." + ext)).write_bytes(source.read(f"packets/{name}.{ext}"))
            print("ORIGINAL", name, json.dumps(receipt, separators=(",", ":")), flush=True)


def compare():
    pins = json.loads((work / "checker/inputs.json").read_bytes())
    if git(formal, "rev-parse", "HEAD") != pins["formal"]:
        raise ValueError("unexpected mathematical library revision")
    loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
    if git(root / "native-loader", "hash-object", str(loader)) != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("unexpected native bootstrap")
    api = runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    lake = lean.parent / "lake.exe"
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if pins["kernel"] not in version:
        raise ValueError("unexpected kernel")
    with (result / "mathlib-cache.log").open("wb") as log:
        subprocess.run([lake, "exe", "cache", "get"], cwd=formal, stdout=log, stderr=subprocess.STDOUT, check=True)
    if git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != pins["mathlib"]:
        raise ValueError("unexpected Mathlib")
    search_path = subprocess.check_output([lake, "env", sys.executable, "-c",
        "import os; print(os.environ.get('LEAN_PATH', ''))"], cwd=formal, text=True).strip()
    build = result / "comparison"
    build.mkdir(exist_ok=True)
    with ZipFile(original) as archive:
        helper_object = archive.read("packets/PackedHelpers.olean")
        original_helper = json.loads((result / "original-receipts/PackedHelpers.json").read_bytes())
        if not original_helper["passed"] or digest(helper_object) != original_helper["object"]:
            raise ValueError("the accepted research helper object does not match its receipt")
        (build / "PackedHelpers.olean").write_bytes(helper_object)
        for order, limit in [(3, 90), (10, 150), (12, 300), (13, 480)]:
            name = f"P{order:02d}"
            before = archive.read(f"packets/{name}.lean")
            if digest(before) != expected[order]["module_sha256"] or before.count(b"  decide +kernel\n") != 1:
                raise ValueError("unknown reference proposition")
            source = before.replace(b"  decide +kernel\n", b"  decide_cbv\n")
            file = build / (name + ".lean")
            file.write_bytes(source)
            env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + search_path)
            args = [str(lean), "-j1", "-DmaxRecDepth=32768", "-DwarningAsError=true", str(file)]
            started = time.monotonic()
            try:
                proc = subprocess.run(args, cwd=formal, env=env, capture_output=True, timeout=limit)
                status, stdout, stderr = proc.returncode, proc.stdout, proc.stderr
            except subprocess.TimeoutExpired as error:
                status, stdout, stderr = 124, error.stdout or b"", error.stderr or b""
            (build / (name + ".stdout")).write_bytes(stdout)
            (build / (name + ".stderr")).write_bytes(stderr)
            receipt = dict(order=order, source_sha256=digest(source), kernel=version, exit=status,
                           elapsed=round(time.monotonic()-started, 3), time_limit=limit, command=args,
                           cwd=str(formal), worker_commit=os.environ["GITHUB_SHA"])
            if status == 0 and not stderr:
                receipt["axioms"] = api["axioms"](stdout.decode(), expected[order]["declaration"])
                receipt["passed"] = True
            else:
                receipt["passed"] = False
            save(build / (name + ".json"), receipt)
            print("CBV", name, json.dumps(receipt), flush=True)
            print(stdout.decode(errors="replace"), stderr.decode(errors="replace"), flush=True)
            if not receipt["passed"]:
                return 1
    return 0


if sys.argv[1] == "archive":
    archive_receipts()
elif sys.argv[1] == "compare":
    sys.exit(compare())
else:
    raise ValueError("select archive or compare")
