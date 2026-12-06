"""Check the original native receipts, or compile the same sources in a prepared Lean project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "lean"
RECEIPTS = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit_output(data):
    audited = {}
    warnings, errors = [], []
    for line in data.splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        value = msg.get("data", "").strip()
        if msg.get("severity") == "warning":
            warnings.append(value)
        if msg.get("severity") == "error":
            errors.append(value)
        match = re.fullmatch(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", value)
        if match:
            audited[match[1]] = [a.strip() for a in match[2].split(",") if a.strip()]
        match = re.fullmatch(r"'([^']+)' does not depend on any axioms", value)
        if match:
            audited[match[1]] = []
    return audited, warnings, errors


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, help="recompile in an existing checkout with its pinned dependencies built")
    args = parser.parse_args()
    manifest = json.loads((RECEIPTS / "complete-staging.json").read_bytes())
    receipt = json.loads((RECEIPTS / "integrated-receipt.json").read_bytes())
    modules = manifest["modules"]
    check(len(set(modules)) == len(modules) == 30, "incomplete module list")
    check(set(receipt["modules"]) == set(modules) and receipt["all_accepted"], "incomplete kernel receipt")
    total = 0
    with tempfile.TemporaryDirectory(prefix="erdos-107-") as folder:
        build = Path(folder)
        if args.formal:
            formal = args.formal.resolve()
            for path, expected in [(formal, FORMAL), (formal / ".lake/packages/mathlib", MATHLIB)]:
                actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
                check(actual == expected, f"wrong revision at {path}")
            tool = subprocess.check_output(["lake", "env", "python3", "-c",
                "import shutil; print(shutil.which('lean'))"], cwd=formal, text=True).strip()
            version = subprocess.check_output([tool, "--version"], cwd=formal, text=True)
            check("4.33.1" in version and LEAN_COMMIT in version, "wrong Lean version")
            lake_path = subprocess.check_output(["lake", "env", "python3", "-c",
                "import os; print(os.environ['LEAN_PATH'])"], cwd=formal, text=True).strip()
            paths = [str((formal / item).resolve()) for item in lake_path.split(os.pathsep) if item]
            env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(build), *paths])}
        for name in modules:
            relative = Path(*name.split("."))
            source = (SOURCE / relative).with_suffix(".lean")
            original = receipt["modules"][name]
            src = source.read_bytes()
            log = (RECEIPTS / "logs" / (name + ".log")).read_bytes()
            check(digest(src) == original["source_sha256"] == manifest["generated"][name], f"source digest: {name}")
            check(digest(log) == original["stdout_sha256"], f"stdout digest: {name}")
            check(original["accepted"] and original["exit"] == 0, f"native exit: {name}")
            audited, warnings, errors = audit_output(log)
            expected = set(re.findall(r"(?m)^#print axioms ([\w.]+)\s*$", src.decode()))
            check(set(audited) == expected and audited == original["axioms"], f"axiom transcript: {name}")
            check(all(set(ax) <= ALLOWED for ax in audited.values()), f"forbidden axiom: {name}")
            check(not errors and warnings == original["warnings"], f"diagnostic transcript: {name}")
            is_upstream = name in manifest["canonical_modules"]
            check(is_upstream or not warnings, f"warning in a contributed source: {name}")
            total += len(audited)
            if args.formal:
                obj = (build / relative).with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                command = [tool, "-j1", "-DautoImplicit=false"]
                if not is_upstream:
                    command.append("-DwarningAsError=true")
                command += ["--json", "--root=" + str(SOURCE), "-o", str(obj), str(source)]
                run = subprocess.run(command, cwd=formal, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                fresh, warnings, errors = audit_output(run.stdout)
                if run.returncode or not obj.exists() or fresh != audited or errors or (warnings and not is_upstream):
                    raise SystemExit(name + "\n" + run.stdout.decode(errors="replace"))
        check(total == 57, "incomplete declaration audit")
    print(f"{len(modules)} source files, {total} named declarations, all evidence matched")


if __name__ == "__main__":
    main()
