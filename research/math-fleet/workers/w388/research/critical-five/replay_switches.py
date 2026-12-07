"""Replay the two finite Lean results and the exact integer examples."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(lean):
    source = Path(__file__).resolve().parent
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
    result = {"lean": version, "modules": {}, "computations": {}}
    with tempfile.TemporaryDirectory() as stage:
        work = Path(stage)
        for module, declarations in (
            ("FiveReroute", ["WheelFiveSwitch.small_cofactor", "WheelFiveSwitch.reassign_matching"]),
            ("FiveSecond", ["WheelFiveSecond.private_cofactor", "WheelFiveSecond.reassign_matching"]),
        ):
            name = module + ".lean"
            data = (source / name).read_bytes()
            (work / name).write_bytes(data)
            args = [lean, "-j1", "-DwarningAsError=true", "--json", "-o", module + ".olean", name]
            start = time.monotonic()
            run = subprocess.run(args, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode != 0:
                sys.stderr.buffer.write(run.stdout)
            run.check_returncode()
            diagnostics = [json.loads(line) for line in run.stdout.splitlines()]
            assert len(diagnostics) == len(declarations)
            assert all(row["severity"] == "information" for row in diagnostics)
            for row, decl in zip(diagnostics, declarations):
                assert row["data"].startswith("'" + decl + "' depends on axioms: [")
                axioms = row["data"].split("[")[1].split("]")[0].split(", ")
                assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
            result["modules"][module] = {
                "argv": args, "exit": run.returncode, "elapsed_seconds": round(time.monotonic()-start, 3),
                "source_sha256": sha(data), "stdout_sha256": sha(run.stdout),
                "olean_sha256": sha((work / (module + ".olean")).read_bytes()),
                "diagnostics": diagnostics,
            }
        for script, extra, expected in (
            ("verify_five_switch.py", [], "five-switch-audit.json"),
            ("five_example.py", ["100000"], "five-example-100000.json"),
            ("verify_second_switch.py", [], "second-switch-audit.json"),
        ):
            run = subprocess.run([sys.executable, str(source / script), *extra], check=True,
                                 stdout=subprocess.PIPE)
            assert run.stdout == (source / expected).read_bytes(), script
            result["computations"][script] = {"argv": [sys.executable, script, *extra],
                                               "exit": 0, "stdout_sha256": sha(run.stdout)}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="path to the registered Lean 4.33.1 executable")
    print(json.dumps(replay(parser.parse_args().lean), indent=2))
