"""Compile requested Mathlib-only components under the registered toolchain.

Run in a clean, pinned formal-conjectures checkout. Each declared component gets
its own exact source, compiler/audit logs and receipt, even if a sibling fails.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PACKET = Path("research/math-fleet/workers/w162")


def git_output(checkout, *args):
    return subprocess.check_output(["git", "-C", checkout, *args], text=True).strip()


def run_logged(directory, phase, command):
    proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (directory / f"{phase}.log").write_bytes(proc.stdout)
    return {"command": command, "exit": proc.returncode}, proc.stdout.decode(errors="replace")


def check(evidence, out, name, specification):
    directory = out / name
    directory.mkdir()
    source = evidence / PACKET / f"{name}.lean"
    original = source.read_bytes()
    blob = git_output(evidence, "rev-parse", f"HEAD:{PACKET}/{source.name}")
    if blob != specification["blob"] or git_output(evidence, "hash-object", str(source)) != blob:
        raise ValueError(f"{name} source disagrees with the requested Git blob")
    shutil.copyfile(source, directory / source.name)
    module = f"StormerCI{name}"
    lean_file = Path(f"{module}.lean")
    lean_file.write_bytes(original)
    output = Path(".lake/build/lib/lean") / f"{module}.olean"
    output.parent.mkdir(parents=True, exist_ok=True)
    result = {"source": str(PACKET / source.name), "blob": blob,
              "source_sha256": hashlib.sha256(original).hexdigest(), "passed": False}
    compile_result, log = run_logged(directory, "compile", ["lake", "env", "lean", "-o", str(output), str(lean_file)])
    result["compile"] = compile_result
    for label in ("error", "warning"):
        result[f"compiler_{label}s"] = len(re.findall(rf": {label}:", log))
    if compile_result["exit"] == 0:
        result["olean_sha256"] = hashlib.sha256(output.read_bytes()).hexdigest()
        names = specification["declarations"]
        if not names or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", n) for n in names):
            raise ValueError(f"Invalid declarations for {name}")
        audit = Path(f"{module}Audit.lean")
        audit.write_text(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in names))
        shutil.copyfile(audit, directory / "audit.lean")
        audit_result, log = run_logged(directory, "audit", ["lake", "env", "lean", str(audit)])
        result["audit"] = audit_result
        axioms = {}
        for theorem in names:
            text = re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]", log)
            if text:
                axioms[theorem] = sorted(a.strip() for a in text[1].split(",") if a.strip())
            elif f"'{theorem}' does not depend on any axioms" in log:
                axioms[theorem] = []
        result["axioms"] = axioms
        result["passed"] = (audit_result["exit"] == 0 and set(axioms) == set(names)
                            and all(set(used) <= ALLOWED_AXIOMS for used in axioms.values()))
    (directory / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{name}: {'passed' if result['passed'] else 'failed'}; "
          f"{shlex.join(compile_result['command'])} -> {compile_result['exit']}", flush=True)
    if not result["passed"]:
        print(log[-9000:], flush=True)
    return result


def main():
    evidence, out = (Path(x).resolve() for x in sys.argv[1:])
    out.mkdir(exist_ok=True)
    request = json.loads((evidence / PACKET / "checker-request.json").read_bytes())
    if not request or any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", n) for n in request):
        raise ValueError("Invalid requested modules")
    with ThreadPoolExecutor(max_workers=2) as workers:
        futures = {n: workers.submit(check, evidence, out, n, spec) for n, spec in request.items()}
        components = {}
        for name, future in futures.items():
            try:
                components[name] = future.result()
            except Exception as exc:
                components[name] = {"passed": False, "error": str(exc)}
                print(f"{name}: {exc}", flush=True)
    receipt = {"kind": "supplemental_mathlib_component_replay",
               "worker_commit": git_output(evidence, "rev-parse", "HEAD"),
               "formal_conjectures": git_output(".", "rev-parse", "HEAD"),
               "mathlib": git_output(".lake/packages/mathlib", "rev-parse", "HEAD"),
               "lean": subprocess.check_output(["lake", "env", "lean", "--version"], text=True).strip(),
               "job_run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "components": components, "passed": all(v["passed"] for v in components.values())}
    (out / "result.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return 0 if receipt["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
