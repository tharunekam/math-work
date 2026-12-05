"""Replay the exact support table and compile its Lean transfer with W110's checked theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

WORK = Path.cwd()
FORMAL = WORK / "formal"
SOURCE = WORK / "evidence/research/math-fleet/workers/w160/vega16"
RESULT = WORK / "result"
RESULT.mkdir(exist_ok=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    variables = json.loads((WORK / "support/runtime.json").read_text())["vars"]
    env = os.environ.copy()
    for key, val in variables.items():
        env[key] = val.replace("@WORK@", str(WORK)).replace("@TEMP@", os.environ["RUNNER_TEMP"])
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    assert "4.33.1" in version and "819816b" in version, version
    receipt = {"worker_commit": os.environ["GITHUB_SHA"], "lean": version, "modules": {}}
    modules = ["W160Mask", "RobustHalf", "Vega16Band", "CoreCircle", "DefectTransfer",
               "Vega13Fold", "Vega13Table", "Vega13Heavy"]
    for module in modules:
        original = SOURCE / (module + ".lean")
        if not original.is_file():
            original = SOURCE / "thirteen" / (module + ".lean")
        dest = FORMAL / original.name
        shutil.copyfile(original, dest)
        targets = {"Vega13Fold": ["W160Vega13Fold.exceptional", "W160Vega13Fold.bypass_endpoint"],
                   "Vega13Table": ["W160Vega13Fold.Table.good"],
                   "Vega13Heavy": ["W160Vega13Fold.of_pentagon_heavy"]}.get(module, [])
        if targets:
            with dest.open("a") as out:
                for target in targets:
                    print("\n#print axioms", target, file=out)
        cmd = ["lean", "-j1", "-o", module + ".olean", dest.name]
        p = subprocess.run(cmd, cwd=FORMAL, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        (RESULT / (module + ".log")).write_text(p.stdout)
        print(module, p.returncode, p.stdout, flush=True)
        rec = {"command": cmd, "source_sha256": digest(original), "checker_input_sha256": digest(dest),
               "exit": p.returncode}
        receipt["modules"][module] = rec
        (RESULT / "check.json").write_text(json.dumps(receipt, indent=2) + "\n")
        if p.returncode:
            raise RuntimeError("Lean rejected " + module)
        if any(token in p.stdout for token in ("sorryAx", "declaration uses 'sorry'", "error:")):
            raise ValueError("invalid diagnostics for " + module)
        rec["axioms"] = {}
        for target in targets:
            pattern = re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]"
            found = re.search(pattern, p.stdout)
            if found:
                deps = [x.strip() for x in found[1].split(",")]
            elif f"'{target}' does not depend on any axioms" in p.stdout:
                deps = []
            else:
                raise ValueError("missing axiom report for " + target)
            if set(deps) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("unexpected axioms for " + target)
            rec["axioms"][target] = deps
        rec["object_sha256"] = digest(FORMAL / (module + ".olean"))
        (RESULT / "check.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
