"""Compile all 70 ordinary Lean certificate blocks and reimport the exact aggregate."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from emit_small_polygon_checks import generate


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def check(name, packet, results):
    source = Path(name + ".lean")
    obj = source.with_suffix(".olean")
    log = results / (name + ".log")
    command = ["lean", "-j1", "-o", str(obj), str(source)]
    before = time.monotonic()
    print("+", *command, flush=True)
    with log.open("w") as handle:
        result = subprocess.run(command, stdout=handle, stderr=subprocess.STDOUT)
    audit = subprocess.run([sys.executable, str(packet / "checks/audit_lean_log.py"), str(source), str(log)],
                          capture_output=True, text=True)
    record = {"name": name, "source_sha256": digest(source), "command": command,
              "exit": result.returncode, "audit_exit": audit.returncode, "log_sha256": digest(log),
              "elapsed_seconds": round(time.monotonic()-before, 2)}
    if result.returncode or audit.returncode:
        print(log.read_text(), audit.stdout, audit.stderr, flush=True)
    else:
        record["object_sha256"] = digest(obj)
    print(json.dumps(record), flush=True)
    shutil.copy2(source, results / source.name)
    (results / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    return result.returncode == 0 and audit.returncode == 0


def main(packet, results):
    packet = packet.resolve()
    results = results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    generate(packet, Path.cwd())
    data = json.loads((packet / "certificates/polygon/small-ring-witnesses.json").read_text())
    # Interleave expensive and inexpensive strata; each Lean process checks one ordinary source.
    order = sorted(enumerate(data["strata"]), key=lambda x: -len(x[1]["witnesses"]))
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(2, os.cpu_count() or 1)) as pool:
        futures = [pool.submit(check, "SmallRingCase" + str(i), packet, results) for i, _ in order]
        checked = [future.result() for future in concurrent.futures.as_completed(futures)]
    if not all(checked):
        return 1
    if not check("SmallRingAllCases", packet, results):
        return 1
    isolated = Path("SmallRingIsolated.lean")
    isolated.write_text("""import SmallRingAllCases
import SmallRingCertified
namespace Erdos132.SmallRingIsolated
open SmallRingWitnessData SmallRingGrade
theorem complete : strata.toList.all grade = true := SmallRingCases.all_checked
end Erdos132.SmallRingIsolated
#print axioms Erdos132.SmallRingIsolated.complete
#print axioms Erdos132.SmallRingCertified.from_collision
""")
    return 0 if check(isolated.stem, packet, results) else 1


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2])))
