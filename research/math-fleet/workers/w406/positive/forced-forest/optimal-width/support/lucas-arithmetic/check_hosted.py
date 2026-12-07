"""Run the source-pinned retained-prime graph on the native Windows compiler."""
from datetime import datetime, timezone
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

WORKSPACE = Path(os.environ["GITHUB_WORKSPACE"])
HERE = (WORKSPACE / "work/research/math-fleet/workers/w406/positive/forced-forest/"
        "optimal-width/support/lucas-arithmetic")
OUTPUT = WORKSPACE / "lucas-native"
SOURCE_COMMIT = "19665dcf7712e0d314cee6fb7d2757c156eddb8b"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(name):
    return json.loads((HERE / name).read_bytes())


def stage():
    source = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    if source != SOURCE_COMMIT:
        raise ValueError("The original mathematical source checkout changed")
    OUTPUT.mkdir()
    shutil.copytree(HERE / "MathFleet", OUTPUT / "MathFleet")
    scalar = manifest("manifest.json")
    api = manifest("primality-api.json")
    pilot = manifest("primality-pilot.json")
    final = manifest("primality-final.json")
    core = scalar["modules"][0]
    first = scalar["modules"][1]
    if (core["module"] != "MathFleet.W406.LucasArithmetic.Core"
            or first["module"] != "MathFleet.W406.LucasArithmetic.Batch000"):
        raise ValueError("Unexpected arithmetic plan order")
    # The pilot imports the same Mathlib primality module as the API. Its
    # previous inherited 512 MiB scalar bound killed the interpreter before
    # an elaboration result. Keep arithmetic-only modules at their original bound.
    pilot["modules"][0]["memory_limit_mib"] = 1024
    final["modules"][0]["memory_limit_mib"] = 2048
    modules = [core, *api["modules"], first, *pilot["modules"],
               *scalar["modules"][2:], *final["modules"]]
    if len(modules) != 71 or len({row["module"] for row in modules}) != 71:
        raise ValueError("Incomplete or repeated prime graph")
    for row in modules:
        if digest(OUTPUT / row["path"]) != row["sha256"]:
            raise ValueError("The planned source differs from its original digest")
    plan = {
        "source_commit": source,
        "formal_conjectures": FORMAL_COMMIT,
        "mathlib": MATHLIB_COMMIT,
        "checked_entries": final["checked_entries"],
        "targets": final["targets"],
        "modules": modules,
    }
    (OUTPUT / "manifest-hosted.json").write_text(
        json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    shutil.copy2(HERE / "check_scalar_modules.py", OUTPUT / "check_scalar_modules.py")


def check():
    formal = WORKSPACE / "formal"
    for directory, expected in (
            (formal, FORMAL_COMMIT),
            (formal / ".lake/packages/mathlib", MATHLIB_COMMIT)):
        actual = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()
        if actual != expected:
            raise ValueError("The pinned dependency checkout changed")
    environment = json.loads(subprocess.check_output(
        ["lake", "env", "python", "-c",
         "import json,os,shutil;print(json.dumps({'paths':os.environ.get('LEAN_PATH',''),'lean':shutil.which('lean')}))"],
        cwd=formal, text=True))
    lean = Path(environment["lean"]).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("The original Lean 4.33.1 compiler is required")
    paths = []
    for value in environment["paths"].split(os.pathsep):
        if value:
            path = Path(value)
            paths.append(path if path.is_absolute() else (formal / path).resolve())
    paths.append(lean.parent.parent / "lib/lean")
    search_path = OUTPUT / "package-paths.txt"
    search_path.write_text(os.pathsep.join(map(str, paths)), encoding="utf-8")
    (OUTPUT / "lean-version.txt").write_text(version + "\n", encoding="utf-8")
    (OUTPUT / "mathlib.sha").write_text(MATHLIB_COMMIT + "\n", encoding="utf-8")
    subprocess.run(
        [sys.executable, str(OUTPUT / "check_scalar_modules.py"),
         str(OUTPUT), str(lean), "manifest-hosted.json", str(search_path)],
        check=True)


def publish():
    plan = json.loads((OUTPUT / "manifest-hosted.json").read_bytes())
    receipts = OUTPUT / "receipts"
    files = {
        path.name: path.read_text(encoding="utf-8", errors="replace")
        for path in sorted(receipts.glob("*")) if path.is_file()
    }
    accepted = [
        name for name, raw in files.items()
        if name.endswith(".json") and json.loads(raw).get("accepted") is True
    ]
    record = {
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "source_commit": SOURCE_COMMIT,
        "driver_commit": os.environ["W406_DRIVER_COMMIT"],
        "workflow_commit": os.environ["GITHUB_SHA"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "manifest_sha256": digest(OUTPUT / "manifest-hosted.json"),
        "plan": plan,
        "accepted_module_count": len(accepted),
        "complete": len(accepted) == 71 and "manifest-hosted-complete.json" in files,
        "rss_measurement": "The original driver reports zero when /proc is unavailable on Windows.",
        "files": files,
    }
    raw = (json.dumps(record, indent=2) + "\n").encode()
    (OUTPUT / "hosted-receipt.json").write_bytes(raw)
    destination = (
        "research/math-fleet/workers/w406/positive/forced-forest/"
        "optimal-width/support/lucas-arithmetic/receipts/"
        f"hosted-{os.environ['GITHUB_RUN_ID']}-{os.environ['GITHUB_RUN_ATTEMPT']}.json"
    )
    request = {
        "branch": "research/math-fleet/w406",
        "message": "W406 retain exact native Lucas primality graph result",
        "content": base64.b64encode(raw).decode(),
    }
    endpoint = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/contents/" + destination
    posted = subprocess.run(
        ["gh", "api", "--method", "PUT", endpoint, "--input", "-", "--silent"],
        input=json.dumps(request), text=True)
    if posted.returncode:
        old = json.loads(subprocess.check_output(
            ["gh", "api", endpoint + "?ref=research/math-fleet/w406"], text=True))
        if base64.b64decode(old["content"]) != raw:
            raise ValueError("The existing native receipt has different bytes")


mode = sys.argv[1]
if mode == "stage":
    stage()
elif mode == "check":
    check()
elif mode == "publish":
    publish()
else:
    raise ValueError("Unknown native graph phase")
