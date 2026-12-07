"""Check the prime-width module proofs and each finite Hall cardinality in Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
SOURCE = Path(__file__).resolve().parent


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(source, output, evidence, seconds=450):
    name = source.stem
    log_path = evidence / f"{name}.log"
    cmd = ["lean", "-j1", "-o", str(output / f"{name}.olean"), source.name]
    environment = {**os.environ, "LEAN_PATH": str(output)}
    with log_path.open("w") as sink:
        try:
            process = subprocess.run(
                cmd, cwd=source.parent, env=environment,
                stdout=sink, stderr=subprocess.STDOUT, timeout=seconds, check=False,
            )
            code = process.returncode
        except subprocess.TimeoutExpired:
            code = 124
    log = log_path.read_text()
    reports = {name: sorted({axiom.strip() for axiom in values.split(",") if axiom.strip()})
               for name, values in REPORT.findall(log)}
    printed = re.findall(r"^#print\s+axioms\s+(\S+)", source.read_text(), re.MULTILINE)
    missing = [decl for decl in printed
               if not any(item == decl or item.endswith("." + decl) for item in reports)]
    unexpected = sorted({axiom for axioms in reports.values() for axiom in axioms} - ALLOWED_AXIOMS)
    accepted = code == 0 and bool(reports) and not missing and not unexpected
    print(f"{name}: exit={code} accepted={accepted}", flush=True)
    if not accepted:
        print(log[-4000:], flush=True)
    return {"module": name, "sha256": sha256(source), "exit_code": code, "command": cmd,
            "reports": reports, "missing_reports": missing, "unexpected_axioms": unexpected,
            "accepted": accepted}


def main():
    evidence = Path(sys.argv[1]).resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    results = {}
    summary = evidence / "finite-kernel.json"

    def record(name, result):
        results[name] = result
        summary.write_text(json.dumps(results, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory)
        modules = {
            "Prime59ObstructionNarrow": (), "HallReflection": (),
            "HallDag": ("HallReflection",), "PrimeBitSlots": ("HallReflection",),
            "FastCount": ("HallDag", "PrimeBitSlots"),
        }
        for name, dependencies in modules.items():
            failed = [dep for dep in dependencies if not results[dep]["accepted"]]
            if failed:
                record(name, {"accepted": False, "unavailable_dependencies": failed})
                continue
            folder = SOURCE / "verified" if name == "Prime59ObstructionNarrow" else SOURCE
            record(name, check(folder / f"{name}.lean", output, evidence))
        if results["FastCount"]["accepted"]:
            table = output / "PhaseTable.lean"
            subprocess.run([sys.executable, str(SOURCE / "emit_phase_table.py"), str(table)], check=True)
            (evidence / table.name).write_bytes(table.read_bytes())
            record("PhaseTable", check(table, output, evidence))
        if results.get("PhaseTable", {}).get("accepted"):
            for size in range(18):
                name = f"Prime59Card{size}"
                source = output / f"{name}.lean"
                if size in (0, 14, 15, 16, 17):
                    generator = [str(SOURCE / "emit_lean_replay.py"), str(SOURCE / "hall-111-dag.json"),
                                 str(size), "kernel", str(source)]
                else:
                    generator = [str(SOURCE / "emit_chunk_replay.py"), str(SOURCE / "hall-111-dag.json"),
                                 str(size), str(source)]
                subprocess.run([sys.executable, *generator], check=True)
                (evidence / source.name).write_bytes(source.read_bytes())
                record(name, check(source, output, evidence, seconds=1200))
            case_names = [f"Prime59Card{size}" for size in range(18)]
            if all(results[name]["accepted"] for name in case_names):
                name = "Prime59AllCards"
                record(name, check(SOURCE / f"{name}.lean", output, evidence))
    if len(results) != 25 or not all(item["accepted"] for item in results.values()):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
