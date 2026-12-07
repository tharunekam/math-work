"""Check the original strip prerequisites and W51 proofs in one kernel lane."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


repo = Path(__file__).resolve().parents[1]
sponsor = repo / "sponsor/lean"
library = sponsor / ".lake/build/lib/lean"
compiler = repo / "lean-4.35.0-linux/bin/lean"
work = repo / "original/physical-priority-202612070345"
work.mkdir(exist_ok=True)
sponsor_commit = "86e18fa1a764f0b208cb6de174422dfcc345dfdd"
compiler_commit = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
version = subprocess.check_output([compiler, "--version"], text=True).strip()
assert compiler_commit in version
assert subprocess.check_output(
    ["git", "rev-parse", "HEAD"], cwd=sponsor, text=True
).strip() == sponsor_commit


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".temporary")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def check_original(target):
    modules = []

    def visit(module):
        if module in modules:
            return
        source = sponsor / (module.replace(".", "/") + ".lean")
        imports = re.findall(
            r"^(?:(?:public|meta|private)\s+)*import\s+(Ruliology\.[A-Za-z0-9_.]+)",
            source.read_text(), re.M,
        )
        for dependency in imports:
            visit(dependency)
        modules.append(module)

    visit(target)
    for module in modules:
        relative = Path(module.replace(".", "/")).with_suffix(".lean")
        source = sponsor / relative
        output = (library / relative).with_suffix(".olean")
        source_bytes = source.read_bytes()
        blob = hashlib.sha1(
            b"blob " + str(len(source_bytes)).encode() + b"\0" + source_bytes
        ).hexdigest()
        expected_blob = subprocess.check_output(
            ["git", "rev-parse", "HEAD:lean/" + relative.as_posix()],
            cwd=sponsor, text=True,
        ).strip()
        assert blob == expected_blob
        metadata = work / (module + ".json")
        if output.is_file() and output.stat().st_size > 0:
            if not metadata.exists():
                write_json(metadata, {
                    "status": "PREVIOUSLY_PRESENT_OBJECT",
                    "module": module,
                    "sponsor": sponsor_commit,
                    "source_git_blob": blob,
                    "source_sha256": sha(source_bytes),
                    "olean_bytes": output.stat().st_size,
                    "olean_sha256": sha(output.read_bytes()),
                })
            continue

        output.parent.mkdir(parents=True, exist_ok=True)
        stdout_path = work / (module + ".stdout")
        stderr_path = work / (module + ".stderr")
        command = [str(compiler), "-j1", "-M1000", "--json",
                   "-o", str(output), relative.as_posix()]
        start = time.monotonic()
        print("Checking original sponsor module", module, flush=True)
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            child = subprocess.Popen(
                command, cwd=sponsor,
                env={**os.environ, "LEAN_PATH": str(library)},
                stdout=stdout, stderr=stderr,
            )
            while child.poll() is None:
                try:
                    stat = Path("/proc", str(child.pid), "stat").read_text().split()
                    write_json(work / "progress.json", {
                        "module": module,
                        "seconds": round(time.monotonic() - start, 1),
                        "cpu_ticks": int(stat[13]) + int(stat[14]),
                        "resident_kb": int(stat[23]) * 4,
                        "state": stat[2],
                    })
                except OSError:
                    pass
                try:
                    child.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    pass

        stdout_bytes = stdout_path.read_bytes()
        stderr_bytes = stderr_path.read_bytes()
        diagnostics = [
            message for line in stdout_bytes.splitlines()
            if (message := json.loads(line)).get("severity") in ("warning", "error")
        ]
        accepted = (child.returncode == 0 and not stderr_bytes and not diagnostics
                    and output.is_file() and output.stat().st_size > 0)
        write_json(metadata, {
            "status": "STOCK_KERNEL_VERIFIED" if accepted else "CHECK_FAILED",
            "module": module,
            "sponsor": sponsor_commit,
            "compiler": version,
            "command": command,
            "workdir": str(sponsor),
            "source_git_blob": blob,
            "source_sha256": sha(source_bytes),
            "exit": child.returncode,
            "diagnostics": diagnostics,
            "elapsed_s": round(time.monotonic() - start, 3),
            "stdout_sha256": sha(stdout_bytes),
            "stderr_sha256": sha(stderr_bytes),
            "olean_bytes": output.stat().st_size if output.exists() else 0,
            "olean_sha256": sha(output.read_bytes()) if output.exists() else None,
        })
        print("Original result", module, child.returncode, len(diagnostics), flush=True)
        if not accepted:
            return False
    return True


if not check_original("Ruliology.CellularAutomata.Rule30ShieldDiodeMixtures"):
    raise SystemExit(1)

physical = subprocess.run(
    ["python", "-u", "check_monitored.py", "435", "W51SponsorMixedSeven"],
    cwd=repo, check=False,
)

if not check_original("Ruliology.CellularAutomata.Rule30LongRunTails"):
    raise SystemExit(1)

result = subprocess.run(
    ["python", "-u", "check_monitored.py", "435", "W51SponsorStripComparison"],
    cwd=repo, check=False,
)
raise SystemExit(0 if physical.returncode == 0 and result.returncode == 0 else 1)
