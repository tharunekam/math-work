"""Check and retain each small Lucas arithmetic module before advancing."""

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


root = Path(sys.argv[1]).resolve()
lean = Path(sys.argv[2]).resolve()
manifest_name = sys.argv[3] if len(sys.argv) > 3 else "manifest.json"
manifest = json.loads((root / manifest_name).read_bytes())
search_roots = [root]
if len(sys.argv) > 4:
    search_roots.extend(Path(value) for value in Path(sys.argv[4]).read_text().strip().split(os.pathsep))
receipts = root / "receipts"
receipts.mkdir(exist_ok=True)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


compiler_hash = digest(lean)
version = subprocess.check_output([str(lean), "--version"], text=True).strip()
if not re.search(r"Lean \(version 4\.33\.1\b", version):
    raise ValueError("the checked compiler is not the required Lean 4.33.1")
search_path = os.pathsep.join(map(str, search_roots))
environment = {**os.environ, "LEAN_PATH": search_path}
allowed = {"propext", "Classical.choice", "Quot.sound"}
accepted = []

for item in manifest["modules"]:
    source = root / item["path"]
    if digest(source) != item["sha256"]:
        raise ValueError("source differs from its generated manifest")
    objects = {}
    for name in item["imports"]:
        relative = name.replace(".", "/") + ".olean"
        matches = [directory / relative for directory in search_roots
                   if (directory / relative).is_file()]
        if not matches:
            raise FileNotFoundError("missing checked dependency " + name)
        objects[name] = digest(matches[0])
    output = source.with_suffix(".olean")
    label = source.stem
    receipt_file = receipts / (label + ".json")
    if receipt_file.is_file() and output.is_file():
        previous = json.loads(receipt_file.read_bytes())
        if (previous.get("accepted") and previous.get("source_sha256") == item["sha256"]
                and previous.get("compiler_sha256") == compiler_hash
                and previous.get("dependency_objects") == objects
                and previous.get("output_sha256") == digest(output)):
            accepted.append(item["module"])
            print("Restored exact checked module", item["module"], flush=True)
            continue
    memory_limit_mib = item.get("memory_limit_mib", 512)
    wall_limit_seconds = item.get("wall_limit_seconds", 900)
    command = [str(lean), "-j", "1", "-M", str(memory_limit_mib), "--root=" + str(root),
               "-DwarningAsError=true", "-o", str(output), str(source)]
    log = receipts / (label + ".log")
    start = time.monotonic()
    observed_peak_rss = 0
    timed_out = False
    with log.open("wb") as stream:
        process = subprocess.Popen(command, stdout=stream, stderr=subprocess.STDOUT,
                                   cwd=root, env=environment)
        while process.poll() is None:
            try:
                status = Path("/proc") / str(process.pid) / "status"
                match = re.search(r"^VmRSS:\s*(\d+) kB", status.read_text(), re.M)
                if match:
                    observed_peak_rss = max(observed_peak_rss, int(match.group(1)))
            except (FileNotFoundError, ProcessLookupError):
                pass
            if time.monotonic() - start >= wall_limit_seconds:
                timed_out = True
                process.kill()
                process.wait()
                break
            time.sleep(1)
    stdout = log.read_text(errors="replace")
    theorem = item["theorem"]
    axioms = None
    if theorem:
        lines = [line for line in stdout.splitlines() if line.startswith("'" + theorem + "'")]
        if len(lines) == 1:
            match = re.search(r"depends on axioms:\s*\[([^]]*)\]", lines[0])
            if match:
                axioms = [value.strip() for value in match[1].split(",") if value.strip()]
            elif "does not depend on any axioms" in lines[0]:
                axioms = []
    valid = (process.returncode == 0 and output.is_file()
             and (theorem is None or axioms is not None and set(axioms) <= allowed))
    record = {
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "module": item["module"], "source_sha256": item["sha256"],
        "compiler_sha256": compiler_hash, "lean_version": version,
        "dependency_objects": objects, "command": command,
        "environment": {"LEAN_PATH": search_path}, "cwd": str(root),
        "memory_limit_mib": memory_limit_mib, "wall_limit_seconds": wall_limit_seconds,
        "wall_seconds": time.monotonic() - start,
        "observed_peak_rss_kib": observed_peak_rss,
        "exit": process.returncode, "timed_out": timed_out,
        "stdout": stdout, "axioms": axioms, "accepted": valid,
        "output_sha256": digest(output) if output.is_file() else None,
    }
    receipt_file.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({key: record[key] for key in
                      ("module", "exit", "accepted", "wall_seconds", "observed_peak_rss_kib")}),
          flush=True)
    if not valid:
        print(stdout[-3000:], flush=True)
        raise SystemExit(1)
    accepted.append(item["module"])

complete_name = "complete.json" if manifest_name == "manifest.json" else Path(manifest_name).stem + "-complete.json"
(receipts / complete_name).write_text(json.dumps({
    "observed_utc": datetime.now(timezone.utc).isoformat(),
    "checked_entries": manifest["checked_entries"],
    "target_count": manifest["targets"],
    "compiler_sha256": compiler_hash, "modules": accepted,
}, indent=2) + "\n")
print("Completed every exact module in the manifest", flush=True)
