"""Replay all 61 compact numeric certificate chunks with the accepted small core."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time

HERE = Path(__file__).resolve().parent
build, original, prior, executable = (Path(value).resolve() for value in sys.argv[1:5])
build.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(original / "census"))
from accepted_capacities import restore_capacities
from native_project import configure

stock, compiler, restore = configure(build, prior, executable)
archive_root = original / "native/compact23-packed"
manifest = json.loads((archive_root / "manifest.json").read_bytes())
raw = (archive_root / manifest["archive"]).read_bytes()
assert len(raw) == manifest["archive_bytes"]
assert hashlib.sha256(raw).hexdigest() == manifest["archive_sha256"]
expected = {item["path"]: item for item in manifest["members"]}
members = {}
with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
    for member in archive.getmembers():
        assert member.isfile() and member.name in expected and member.name not in members
        data = archive.extractfile(member).read()
        assert len(data) == expected[member.name]["bytes"]
        assert hashlib.sha256(data).hexdigest() == expected[member.name]["sha256"]
        members[member.name] = data
assert set(members) == set(expected)
for name, content in members.items():
    if name.startswith("lean/"):
        destination = build / Path(name).name
        assert destination.name == name[5:]
        destination.write_bytes(content)
origin_caps = restore_capacities(build, compiler)
accepted_core = original / "checker/strict-milestone-0507/NumericPhysicalDecision/NumericPhysicalDecision.lean"
core_bytes = accepted_core.read_bytes()
assert hashlib.sha256(core_bytes).hexdigest() == "188a2bd78b50ea75a5cdc2b42a1543c6819e28dc0d1e37581829f884caf26559"
(build / "NumericPhysicalDecision.lean").write_bytes(core_bytes)

source_folders = [
    original / relative for relative in (
        "census/physical-checked", "census", "boundary", "lean", "forest",
        "unit", "extrema", "affine", "joins", "halves")
]
staged = set()
sources = {}
def stage(module):
    if module == "Std" or module in staged:
        return
    staged.add(module)
    destination = build / (module + ".lean")
    if module in stock.BASE:
        original_bytes, data = stock.pinned_input(module, prior)
        if destination.exists():
            assert destination.read_bytes() in (original_bytes, data), module
        destination.write_bytes(data)
    elif not destination.exists():
        candidates = [folder / destination.name for folder in source_folders
                      if (folder / destination.name).is_file()]
        assert candidates, module
        data = candidates[0].read_bytes()
        assert all(path.read_bytes() == data for path in candidates), module
        destination.write_bytes(data)
    sources[module] = hashlib.sha256(destination.read_bytes()).hexdigest()
    for dependency in stock.imports(destination):
        stage(dependency)

stage("NumericPhysicalDecision")
runs = []
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
def checked_process(working, log, *arguments):
    command = [str(executable), "-DwarningAsError=true", "-M4096", *arguments]
    target = None
    if "-o" in arguments:
        target = working / arguments[arguments.index("-o") + 1]
        target.unlink(missing_ok=True)
    log.with_suffix(".command").write_text(json.dumps(command) + "\n", encoding="utf-8")
    start = time.monotonic()
    result = None
    timed_out = False
    try:
        with log.open("w", encoding="utf-8", newline="\n") as stream:
            result = subprocess.run(
                command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                stdout=stream, stderr=subprocess.STDOUT, timeout=1800)
    except subprocess.TimeoutExpired:
        timed_out = True
    output = log.read_text(encoding="utf-8")
    reports = []
    for line in output.splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            line.strip())
        if match:
            axioms = [name.strip() for name in (match[2] or "").split(",") if name.strip()]
            reports.append({"declaration": match[1], "axioms": axioms})
    source = working / arguments[-1]
    record = {
        "module": source.stem,
        "compiler": compiler,
        "command": command,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "elapsed_seconds": time.monotonic() - start,
        "exit_status": None if result is None else result.returncode,
        "timed_out": timed_out,
        "stdout": output,
        "axiom_reports": reports,
    }
    if target is not None and target.exists():
        record["object_bytes"] = target.stat().st_size
        record["object_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
    record["accepted"] = (
        result is not None and result.returncode == 0
        and all(set(report["axioms"]) <= allowed_axioms for report in reports)
        and re.search(r"(?m)\b(?:warning|error):", output) is None
        and (target is None or record.get("object_bytes", 0) > 64))
    log.with_suffix(".execution.json").write_text(
        json.dumps(record, indent=2) + "\n", encoding="utf-8")
    runs.append(record)
    print("W382_NUMERIC_RESULT " + json.dumps(record), flush=True)
    assert record["accepted"], record

stock.checked_process = checked_process
restore("NumericPhysicalDecision")
stock.kernel(build, "NumericPhysicalPartitions")
mode = os.environ.get("W382_NUMERIC_STAGE", "all")
sys.path.insert(0,str(HERE))
from per_row import base, regroup
base(build)
stock.kernel(build, "NumericPhysicalCons")
bank = json.loads(members["numeric.json"])
programs = {int(w): (upper,int(code,16)) for w,upper,code in bank["rows"]}
assert len(programs)==2894
if mode == "pilot":
    indices = [0]
elif mode == "all":
    indices = range(61)
elif mode == "join":
    indices = []
else:
    shard = int(mode)
    assert 0 <= shard < 12
    indices = range(shard or 12,61,12)
objects = {}
for index in indices:
    tag = f"{index:02}"
    data_name = "NumericPhysicalData"+tag
    part_name = "NumericPhysicalPart"+tag
    stock.kernel(build, data_name)
    expected = regroup(build,index,members["lean/"+part_name+".lean"].decode("utf-8"),programs,bank["partitions"])
    for module, names in expected.items():
        stock.kernel(build,module)
        actual = {r["declaration"] for r in runs[-1]["axiom_reports"]}
        assert actual == set(names), (module,actual)
    stock.kernel(build,part_name)
    ns="Erdos142Interval90.PhysicalDecision.Numeric.Full."
    assert {r["declaration"] for r in runs[-1]["axiom_reports"]} == {ns+"checked"+tag,ns+"headers"+tag}
    for module in [data_name,*expected,part_name]:
        obj = build/(module+".olean")
        objects[obj.name] = hashlib.sha256(obj.read_bytes()).hexdigest()
if mode not in {"all","join"}:
    summary={"commit":os.environ["GITHUB_SHA"],"compiler":compiler,"shard":mode,"parts":list(indices),
             "objects":objects,"exit_status":0}
    (build/("row-shard-"+mode+".json")).write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
    print("W382_ROW_SHARD "+json.dumps({k:v for k,v in summary.items() if k!="objects"}),flush=True)
    sys.exit(0)
if mode == "join":
    previous=Path("verified-parts").resolve()
    all_indices=[]
    for shard in ["pilot",*range(12)]:
        results=list(previous.glob("**/row-shard-"+str(shard)+".json"))
        assert len(results)==1
        row=json.loads(results[0].read_bytes())
        assert (row["commit"],row["compiler"],row["exit_status"])==(os.environ["GITHUB_SHA"],compiler,0)
        assert row["parts"]==([0] if shard=="pilot" else list(range(shard or 12,61,12)))
        all_indices.extend(row["parts"])
        for name,digest in row["objects"].items():
            assert Path(name).name==name and name.startswith("NumericPhysical") and name.endswith(".olean")
            raw=(results[0].parent/name).read_bytes()
            assert hashlib.sha256(raw).hexdigest()==digest
            (build/name).write_bytes(raw)
    assert sorted(all_indices)==list(range(61))
stock.kernel(build, "NumericPhysicalData")
namespace = "Erdos142Interval90.PhysicalDecision.Numeric.Full"
lines = ["import NumericPhysicalData"]
lines += [f"import NumericPhysicalPart{index:02}" for index in range(61)]
checks = ", ".join(f"checked{index:02}" for index in range(61))
headers = ", ".join(f"headers{index:02}" for index in range(61))
lines += [
    "",
    "namespace " + namespace,
    "open FourTermInterval FourTermInterval.Extrema",
    "set_option maxHeartbeats 0",
    "set_option maxRecDepth 65536",
    "",
    "theorem checkedAll : rows.all (Entry.check partitions leafBits) = true := by",
    f"  simp only [rows, List.all_append, {checks}, Bool.and_self]",
    "",
    "theorem headersAll :",
    "    rows.all (fun entry => decide (entry.upper = 17 ∧ entry.left < 2^45)) = true := by",
    f"  simp only [rows, List.all_append, {headers}, Bool.and_self]",
    "",
    "theorem bound_of_member {entry : Entry} (member : entry ∈ rows)",
    "    {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = entry.left) :",
    "    count s 45 45 ≤ entry.upper :=",
    "  rows_sound checkedAll member free fixed",
    "",
    "#print axioms checkedAll",
    "#print axioms headersAll",
    "#print axioms bound_of_member",
    "end " + namespace,
    "",
]
module = "NumericPhysicalAll"
(build / (module + ".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")
stock.kernel(build, module)
axioms = stock.audit(build, "AuditNumericPhysicalAll", [
    (module, namespace + "." + name)
    for name in ("checkedAll", "headersAll", "bound_of_member")
])
assert len(axioms) == 3
receipt = {
    "source_commit": os.environ["GITHUB_SHA"],
    "original_source": "1df5e659e9092820116facf2d065e6cdc9ff01b3",
    "compiler": compiler,
    "run_id": os.environ["GITHUB_RUN_ID"],
    "source_archive_sha256": manifest["archive_sha256"],
    "source_archive_members": len(members),
    "capacity_source": origin_caps["worker"],
    "core_source_sha256": hashlib.sha256(core_bytes).hexdigest(),
    "source_closure_sha256": sources,
    "concrete_23_point_cases": 2892,
    "completed_parts": 61,
    "axioms": axioms,
    "exact_commands_and_outputs": runs,
    "full_catalogue_coverage_linked": False,
    "global_upper40_kernel_verified": False,
    "exit_status": 0,
}
(build / "numeric-complete-receipt.json").write_text(
    json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print("W382_NUMERIC_COMPLETE " + json.dumps({
    "cases": 2892, "parts": 61, "axioms": axioms, "exit_status": 0
}), flush=True)
