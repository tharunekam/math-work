"""Compile and audit one bounded, separately archived segment of the H10 certificate."""
from hashlib import file_digest, sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
import resource
import signal
from pathlib import Path
import shutil
import subprocess
import sys
import time


GROUPS = {
    "control": ["W96FieldPairs", "W96AffineFieldGraph", "W96IndexedExceptions",
                "W96ExceptionControl", "W96FieldLookup", "W69Compact", "W96FiniteOrder"],
    "regular": ["W96H10Regular"],
    "data": ["W96H10FieldData"],
    "order": ["W96H10FieldKeyOrder"],
    "rows-0": ["W96H10FieldRows0", "W96H10FieldRows6"],
    "rows-12": ["W96H10FieldRows12", "W96H10FieldRows18"],
    "rows-24": ["W96H10FieldRows24", "W96H10FieldRows30"],
    "complete": ["W96H10FieldFull"],
}


def resident_kib(process_group):
    """Count proportional resident memory so shared Lean mappings are charged once."""
    total = 0
    page_kib = os.sysconf("SC_PAGE_SIZE") // 1024
    for stat in Path("/proc").glob("[0-9]*/stat"):
        try:
            fields = stat.read_text().rsplit(")", 1)[1].split()
            if int(fields[2]) != process_group:
                continue
            kib = int(fields[21]) * page_kib
            try:
                for line in (stat.parent / "smaps_rollup").read_text().splitlines():
                    if line.startswith("Pss:"):
                        kib = int(line.split()[1])
                        break
            except (FileNotFoundError, ProcessLookupError, PermissionError):
                pass
            total += kib
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return total


def timed(command, output, seconds, limit_kib=6 * 1024 * 1024):
    start = time.monotonic()
    deadline = start + seconds
    peak_resident = 0
    with output.open("wb") as stream:
        with subprocess.Popen(command, stdout=stream, stderr=subprocess.STDOUT,
                              start_new_session=True) as proc:
            while (code := proc.poll()) is None:
                peak_resident = max(peak_resident, resident_kib(proc.pid))
                exceeded_memory = limit_kib is not None and peak_resident > limit_kib
                if exceeded_memory or time.monotonic() >= deadline:
                    reason = "resident-memory limit exceeded" if exceeded_memory else "timeout"
                    stream.write(("\nH10 verifier: " + reason + "\n").encode())
                    stream.flush()
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    proc.wait()
                    code = 125 if exceeded_memory else 124
                    break
                try:
                    code = proc.wait(timeout=0.5)
                    break
                except subprocess.TimeoutExpired:
                    continue
    size = output.stat().st_size
    with output.open("rb") as stream:
        digest = file_digest(stream, "sha256").hexdigest()
        stream.seek(0)
        if size <= 65536:
            excerpt = stream.read()
        else:
            excerpt = stream.read(32768)
            stream.seek(-32768, 2)
            excerpt += b"\n[full output in log]\n" + stream.read()
    return {"exit": code, "seconds": round(time.monotonic()-start, 2),
            "output_sha256": digest, "output_bytes": size, "output": excerpt.decode(errors="replace"),
            "process_group_peak_pss_kib": peak_resident, "resident_limit_kib": limit_kib,
            "child_peak_rss_kib_to_date": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}


def main():
    sources, receipts, checker, group = sys.argv[1:]
    sources, receipts, checker = (Path(p).resolve() for p in [sources, receipts, checker])
    dest = receipts / group
    dest.mkdir(parents=True)
    native = dest / "objects"
    native.mkdir()
    spec = spec_from_file_location("field_checks", checker)
    checks = module_from_spec(spec)
    spec.loader.exec_module(checks)
    manifest = json.loads((sources / "helpers.json").read_text())
    if sorted(n + ".lean" for files in GROUPS.values() for n in files) != sorted(manifest):
        raise ValueError("segment names do not partition the pinned H10 manifest")
    objects = Path("FieldObjects").resolve()
    objects.mkdir(exist_ok=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    initial = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    os.environ["LEAN_PATH"] = str(objects) + ":" + initial
    report = {"commit": os.environ["GITHUB_SHA"], "formal": os.environ["FORMAL"],
              "mathlib": os.environ["MATHLIB"], "group": group,
              "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
              "files": {}, "passed": False}

    def save():
        path = dest / "field-receipt.json"
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(report, indent=2) + "\n")
        tmp.replace(path)

    save()
    if group == "control":
        external = {line[7:] for name in manifest for line in (sources / name).read_text().splitlines()
                    if line.startswith("import ") and line[7:] + ".lean" not in manifest}
        targets = []
        for name in sorted(external):
            parts = name.replace("«", "").replace("»", "").split(".")
            source = Path(*parts).with_suffix(".lean")
            targets.append((str(source) if source.is_file() else "+" + name) + ":olean")
        # Lake prepares the pinned dependencies. Each generated proof and axiom
        # audit below runs separately with its own memory and time allowance.
        report["warm_targets"] = targets
        report["warm"] = timed(["lake", "build", *targets], dest / "warm.log", 600, limit_kib=None)
        save()
        if report["warm"]["exit"]:
            return 1
    for module in GROUPS[group]:
        name = module + ".lean"
        src = sources / name
        body = src.read_bytes()
        row = {"sha256": sha256(body).hexdigest(), "passed": False}
        report["files"][name] = row
        save()
        Path(name).write_bytes(body)
        # The process-group RSS guard reserves room for the runner and the artifact uploader.
        raw_object = objects / (module + ".olean")
        lean = ["lean", "-j1", "-M4096"]
        print("Compiling", name, flush=True)
        row["compile"] = timed(lean + ["-o", str(raw_object), name], dest / (module + ".log"), 540)
        save()
        if row["compile"]["exit"] or row["compile"]["output_bytes"]:
            print(name, row["compile"]["output"][-2500:], flush=True)
            return 1
        names = manifest[name]
        Path("FieldAudit.lean").write_text("import " + module +
            "\n\n/-! Audit the H10 field-certificate declarations. -/\n\n" +
            "".join("#print axioms _root_." + decl + "\n" for decl in names))
        row["audit"] = timed(lean + ["FieldAudit.lean"], dest / (module + ".audit.log"), 100)
        row["passed"] = not row["audit"]["exit"] and checks.axioms_clean(row["audit"]["output"], names)
        if row["passed"]:
            archive_object = native / raw_object.name
            shutil.copyfile(raw_object, archive_object)
            row["object_sha256"] = sha256(archive_object.read_bytes()).hexdigest()
        save()
        print(name, "passed" if row["passed"] else row["audit"]["output"][-2500:], flush=True)
        if not row["passed"]:
            return 1
    report["passed"] = True
    save()
    return 0


if __name__ == "__main__":
    sys.exit(main())
