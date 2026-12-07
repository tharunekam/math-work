"""Recover the 23-point upper bound from all 128 original accepted page objects."""
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / "plan.json").read_text(encoding="utf-8"))
build, original, prior, executable = (Path(value).resolve() for value in sys.argv[1:5])
build.mkdir(parents=True, exist_ok=True)
origin_files = build / "original"
origin_files.mkdir(exist_ok=True)
repository = os.environ["GITHUB_REPOSITORY"]
assert repository == "tharunekam/math-work"
assert os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w382"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def github(path):
    return subprocess.check_output(["gh", "api", f"repos/{repository}/{path}"])

metadata = json.loads(github(f"actions/artifacts/{PLAN['artifact']}"))
assert metadata["workflow_run"]["id"] == PLAN["run"]
assert metadata["workflow_run"]["head_sha"] == PLAN["producer"]
assert metadata["size_in_bytes"] == PLAN["bytes"]
assert metadata["digest"] == "sha256:" + PLAN["sha256"]
assert metadata["expired"] is False
archive_bytes = github(f"actions/artifacts/{PLAN['artifact']}/zip")
assert len(archive_bytes) == PLAN["bytes"]
assert digest(archive_bytes) == PLAN["sha256"]
(build / "original-dense23.zip").write_bytes(archive_bytes)
(build / "original-artifact-metadata.json").write_text(
    json.dumps(metadata, indent=2) + "\n", encoding="utf-8")

original_log = (HERE / "original-job.log").read_bytes()
assert digest(original_log) == PLAN["job_log_sha256"]
completed_pages = []
for line in original_log.decode("utf-8").splitlines():
    match = re.search(r'(\{"page":.*\})$', line)
    if match:
        row = json.loads(match.group(1))
        if row.get("population") == 23:
            completed_pages.append(row)
assert sorted(row["page"] for row in completed_pages) == list(range(128))
assert sum(row["front_nodes"] for row in completed_pages) == PLAN["front_nodes"]

members = {}
with zipfile.ZipFile(io.BytesIO(archive_bytes)) as archive:
    assert archive.testzip() is None
    for item in archive.infolist():
        if item.is_dir():
            continue
        name = PurePosixPath(item.filename).name
        assert name == item.filename and name not in members, item.filename
        data = archive.read(item)
        members[name] = data
        (origin_files / name).write_bytes(data)
assert len(members) == PLAN["members"]

sys.path.insert(0, str(original / "census"))
sys.path.insert(0, str(original / "boundary"))
from masked_partition_project import fold, prepare
stock, compiler, _, _, _ = prepare(
    build, prior, executable, "DensePopulation", "Erdos142Interval90.DensePopulation.P23")
assert (build / "DensePopulation.lean").read_bytes() == members["DensePopulation.lean"]
for name in ("ForwardCap44", "MaskCapacity20Complete", "DensePopulation"):
    assert (build / (name + ".olean")).stat().st_size > 64

page_modules = [f"DensePhysical23Page{index:03}" for index in range(128)]
restored = ["DensePhysical23Data"] + page_modules
source_gate = re.compile(
    r"\b(?:sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*axiom\s", re.M)
original_objects = {}
for module in restored:
    text = members[module + ".lean"].decode("utf-8")
    assert source_gate.search(text) is None, module
    output = members[module + ".log"].decode("utf-8")
    assert re.search(r"(?m)\b(?:warning|error):", output) is None, module
    command = json.loads(members[module + ".command"])
    assert command[-1] == module + ".lean"
    assert command[-3:-1] == ["-o", module + ".olean"]
    obj = members[module + ".olean"]
    assert len(obj) > 64, module
    for extension in (".lean", ".olean"):
        (build / (module + extension)).write_bytes(members[module + extension])
    original_objects[module] = {
        "source_sha256": digest(members[module + ".lean"]),
        "object_sha256": digest(obj),
        "object_bytes": len(obj),
        "command": command,
        "stdout_sha256": digest(members[module + ".log"]),
    }

runs = []
def bounded_process(working, log, *arguments):
    command = [str(executable), "-DwarningAsError=true", "-M4096", *arguments]
    output_object = None
    if "-o" in arguments:
        output_object = working / arguments[arguments.index("-o") + 1]
        assert output_object.name not in members, "Original objects must remain immutable"
        output_object.unlink(missing_ok=True)
    log.with_suffix(".command").write_text(
        json.dumps(command) + "\n", encoding="utf-8")
    started = time.monotonic()
    result = None
    failure = None
    try:
        with log.open("w", encoding="utf-8", newline="\n") as stream:
            result = subprocess.run(
                command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                stdout=stream, stderr=subprocess.STDOUT, timeout=1800)
    except subprocess.TimeoutExpired:
        failure = "timeout after 1800 seconds"
    output = log.read_bytes()
    record = {
        "command": command,
        "cwd": str(working),
        "elapsed_seconds": time.monotonic() - started,
        "exit_status": None if result is None else result.returncode,
        "failure": failure,
        "stdout_sha256": digest(output),
    }
    if output_object is not None and output_object.exists():
        record["object_sha256"] = digest(output_object.read_bytes())
        record["object_bytes"] = output_object.stat().st_size
    log.with_suffix(".execution.json").write_text(
        json.dumps(record, indent=2) + "\n", encoding="utf-8")
    runs.append(record)
    assert result is not None and result.returncode == 0, record
    assert re.search(rb"(?m)\b(?:warning|error):", output) is None, output[-6000:]
    if output_object is not None:
        assert output_object.stat().st_size > 64, output_object

stock.checked_process = bounded_process
namespace = "Erdos142Interval90.DensePopulation.P23"
module = "DensePhysical23Upper"
keys = [f"{index:03}" for index in range(128)]
lines = ["import " + name for name in page_modules]
lines += [
    "",
    "namespace " + namespace,
    "open FourTermInterval FourTermInterval.Extrema",
    "set_option maxHeartbeats 0",
    "set_option maxRecDepth 65536",
    "",
    "def recoveredWords : List Nat := " +
        fold(["page" + key for key in keys], lambda left, right: f"({left} ++ {right})"),
    "theorem recoveredCover :",
    "    RangedCatalogue.Cover 45 12 23 0 4096 recoveredWords :=",
    "  " + fold(["covers" + key for key in keys],
                lambda left, right: f"(RangedCatalogue.append {left} {right})"),
    "theorem recoveredSafe : Safe 23 recoveredWords :=",
    "  " + fold(["safePage" + key for key in keys],
                lambda left, right: f"(safe_append {left} {right})"),
    "theorem upperRecovered {s : Nat → Bool} (free : Free s 90)",
    "    (size : count s 0 45 = 23) : count s 0 90 ≤ 40 :=",
    "  DensePopulation.full recoveredCover recoveredSafe free size",
    "",
    "end " + namespace,
    "",
]
(build / (module + ".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")
stock.kernel(build, module)
declarations = [
    (name, namespace + "." + prefix + f"{index:03}")
    for index, name in enumerate(page_modules)
    for prefix in ("covers", "safePage")
]
declarations += [
    (module, namespace + "." + name)
    for name in ("recoveredCover", "recoveredSafe", "upperRecovered")
]
axioms = stock.audit(build, "AuditDensePhysical23Upper", declarations)
assert len(axioms) == 259
receipt = {
    "compiler": compiler,
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "original_run": PLAN["run"],
    "original_producer": PLAN["producer"],
    "original_artifact": PLAN["artifact"],
    "original_archive_sha256": PLAN["sha256"],
    "original_job_log_sha256": PLAN["job_log_sha256"],
    "completed_original_pages": completed_pages,
    "original_objects": original_objects,
    "theorem": namespace + ".upperRecovered",
    "statement": "Free s 90 -> count s 0 45 = 23 -> count s 0 90 <= 40",
    "source_sha256": digest((build / (module + ".lean")).read_bytes()),
    "object_sha256": digest((build / (module + ".olean")).read_bytes()),
    "axioms": axioms,
    "commands": runs,
    "global_interval_upper_40_proved": False,
    "exit_status": 0,
}
(build / "dense23-upper-receipt.json").write_text(
    json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print(json.dumps({
    "theorem": receipt["theorem"],
    "axiom_reports": len(axioms),
    "original_pages": 128,
    "source_sha256": receipt["source_sha256"],
    "object_sha256": receipt["object_sha256"],
    "exit_status": 0,
}), flush=True)
