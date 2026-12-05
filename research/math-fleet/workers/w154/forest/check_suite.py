"""Compile the staged research modules in dependency order and preserve each result."""
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, seconds):
    started = time.monotonic()
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    try:
        output, _ = proc.communicate(timeout=seconds)
        code = proc.returncode
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        output, _ = proc.communicate()
        code = 124
        output += f"\nTime limit of {seconds}s reached.\n"
    return {"command": command, "exit": code, "output": output,
            "seconds": round(time.monotonic() - started, 2)}


def allowed_report(output, declarations):
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    if len(lines) != len(declarations):
        return False
    for name, line in zip(declarations, lines, strict=True):
        if line == f"'{name}' does not depend on any axioms":
            continue
        pattern = re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]+)\]"
        match = re.fullmatch(pattern, line)
        if not match or not set(match[1].split(", ")) <= ALLOWED:
            return False
    return True


def save(path, value):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    tmp.replace(path)


def main(staged, results):
    sources = json.loads((results / "research-suite.json").read_bytes())["modules"]
    manifest = json.loads((staged / "helpers.json").read_bytes())
    if manifest != {Path(s["file"]).name: s["theorems"] for s in sources}:
        raise ValueError("The staged declarations differ from the source manifest")
    objects = Path("ResearchObjects").resolve()
    objects.mkdir()
    tool = ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"',
            "suite", str(objects)]
    report = {"commit": os.environ["GITHUB_SHA"], "lean": run(["lean", "--version"], 45),
              "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"],
              "files": {}}
    receipt = results / "helper-receipt.json"
    save(receipt, report)
    local = {Path(name).stem for name in manifest}
    seen = set()
    for item in sources:
        name = Path(item["file"]).name
        module = Path(name).stem
        src = staged / name
        data = src.read_bytes()
        if hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError(f"Wrong source for {module}")
        imports = set(re.findall(r"^import (\S+)\s*$", data.decode(), re.M))
        if not (imports & local) <= seen:
            raise ValueError(f"Local imports out of order in {module}")
        seen.add(module)
        Path(name).write_bytes(data)
        result = {"sha256": item["sha256"], "passed": False}
        compile = run(tool + ["-o", str(objects / (module + ".olean")), name], 780)
        result["compile"] = compile
        if compile["exit"] == 0:
            audit_name = "ResearchAxiomAudit.lean"
            Path(audit_name).write_text(f"import {module}\n\n/-! Audit the named research declarations. -/\n\n" + "".join(
                f"#print axioms _root_.{d}\n" for d in item["theorems"]))
            audit = run(tool + [audit_name], 150)
            result["audit"] = audit
            result["passed"] = (not compile["output"].strip() and audit["exit"] == 0
                                and allowed_report(audit["output"], item["theorems"]))
        report["files"][name] = result
        save(receipt, report)
        print(f"{name}: compiler {compile['exit']}, clean audit {result['passed']}", flush=True)
        if not result["passed"]:
            for phase in ("compile", "audit"):
                output = result.get(phase, {}).get("output", "").strip()
                if output:
                    print(f"{name} {phase}:\n{output}", flush=True)
    return all(row["passed"] for row in report["files"].values())


if __name__ == "__main__":
    raise SystemExit(0 if main(*map(Path, sys.argv[1:])) else 1)
