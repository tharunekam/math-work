"""Compile the actual real ten-class theorems from their exact source modules."""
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


def main(root_sources=None):
    variables = json.loads((WORK / "support/runtime.json").read_text())["vars"]
    env = os.environ.copy()
    for key, val in variables.items():
        env[key] = val.replace("@WORK@", str(WORK)).replace("@TEMP@", os.environ["RUNNER_TEMP"])
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    assert "4.33.1" in version and "819816b" in version, version
    receipt = {"worker_commit": os.environ["GITHUB_SHA"], "lean": version, "modules": {}}
    if root_sources is None:
        root_sources = {f"Root{i}": SOURCE / "ten" / "lean" / f"Root{i}.lean" for i in (227, 361, 902)}
    modules = ["Interpolation", "Midpoint", "TenPacket", "TenMeaning", "TenCover", *root_sources]
    failures = []
    for module in modules:
        original = root_sources.get(module, SOURCE / "nine" / (module + ".lean"))
        if not original.is_file():
            original = SOURCE / "ten" / "lean" / (module + ".lean")
        dest = FORMAL / original.name
        shutil.copyfile(original, dest)
        targets = ["W160TenRoot" + module[4:] + ".sparse_root"] if module.startswith("Root") else []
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
            if module in root_sources:
                failures.append(module)
                continue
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

    if failures:
        raise RuntimeError("Lean rejected " + ", ".join(failures))


if __name__ == "__main__":
    main()
