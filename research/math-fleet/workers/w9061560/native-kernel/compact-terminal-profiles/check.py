"""Check the complete three-profile source with the pinned Lean kernel."""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import time


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(source, evidence, label, target, timeout):
    command = ["lean", "-j1", "-DwarningAsError=true", "-o", str(evidence / (label + ".olean")), source.name]
    started = time.monotonic()
    with (evidence / (label + ".stdout")).open("wb") as out, (evidence / (label + ".stderr")).open("wb") as err:
        process = subprocess.Popen(command, cwd=source.parent, stdout=out, stderr=err)
        try:
            status = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
            status = 124
    stdout = (evidence / (label + ".stdout")).read_text()
    stderr = (evidence / (label + ".stderr")).read_text()
    result = {"source": source.name, "sha256": sha(source.read_bytes()), "bytes": source.stat().st_size,
              "target": target, "command": command, "exit_status": status, "wall_seconds": time.monotonic() - started,
              "timeout_seconds": timeout, "maxrss_bytes_on_Darwin": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              "enforced_memory_limit_bytes": None}
    log = evidence / (label + ".json")
    log.write_text(json.dumps(result, indent=2) + "\n")
    print(stdout, flush=True)
    print(stderr, file=sys.stderr, flush=True)
    require(status == 0 and not stderr.strip(), "Kernel rejected " + label)
    marker = re.escape("'" + target + "'")
    found = re.fullmatch(marker + r" depends on axioms:\s*\[([^\]]*)\]", stdout.strip())
    if found:
        axioms = [x.strip() for x in found[1].split(",")]
    else:
        require(stdout.strip() == "'" + target + "' does not depend on any axioms", "Unexpected diagnostics")
        axioms = []
    require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, "Unexpected axiom")
    result.update(status="PASSED", axioms=axioms, olean_sha256=sha((evidence / (label + ".olean")).read_bytes()))
    log.write_text(json.dumps(result, indent=2) + "\n")
    return result


def main():
    source, config, evidence = [Path(v).resolve() for v in sys.argv[1:]]
    evidence.mkdir()
    m = json.loads(config.read_bytes())
    data = source.read_bytes()
    require(len(data) == m["source_bytes"] <= 524288 and sha(data) == m["source_sha256"], "Source binding")
    require(subprocess.check_output(["lean", "--githash"], text=True).strip() == m["compiler"], "Compiler commit")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.33.1," in version, "Compiler version")
    # Check the decoder-independent mathematical implication before any large concrete guard.
    boundary = b"namespace OMA.W315FirstRed.Window.Fast.HuffmanProfile12\n"
    require(data.count(boundary) == 1, "Unexpected proof layout")
    base = source.parent / "GreenCompressedBasis.lean"
    basis_target = "OMA.W315FirstRed.Window.Fast.Compressed.packet"
    base.write_bytes(data.split(boundary, 1)[0] + ("\n#print axioms " + basis_target + "\n").encode("ascii"))
    common = check(base, evidence, "basis", basis_target, 240)
    full = check(source, evidence, "full", m["target"], 1800)
    result = {"status": "PASSED", "compiler": version, "workflow_commit": os.environ["GITHUB_SHA"],
              "basis": common, "full": full, "original_geometric_windows": 277614}
    (evidence / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
