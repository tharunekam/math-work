"""Check the two minimum finite-support sizes after building W114's original local rule."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def main(workspace):
    project = workspace / "formal"
    worker = workspace / "work/research/math-fleet/workers/w406/positive/prime61"
    output = workspace / "results/minimum-outer-native.json"
    module = "MathFleet/W406/MinimumOuterArms"
    source = project / (module + ".lean")
    source.write_bytes((worker / "MinimumOuterArms.lean").read_bytes())
    report = {"source": os.environ["GITHUB_SHA"], "commands": [], "axioms": {}}

    def run(args):
        task = subprocess.run(args, cwd=project, capture_output=True, text=True, encoding="utf-8")
        report["commands"].append({"argv": args, "exit": task.returncode,
                                   "stdout": task.stdout, "stderr": task.stderr})
        output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(task.stdout, task.stderr, flush=True)
        task.check_returncode()
        return task.stdout

    run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
         "-o", ".lake/build/lib/lean/" + module + ".olean", module + ".lean"])
    names = ["MathFleet.W406.MinimumOuterArms.minimum71",
             "MathFleet.W406.MinimumOuterArms.minimum103"]
    audit = project / "AuditMinimumOuterArms.lean"
    audit.write_text("import MathFleet.W406.MinimumOuterArms\n" +
                     "".join("#print axioms " + n + "\n" for n in names), encoding="utf-8")
    result = run(["lake", "env", "lean", "-DwarningAsError=true", audit.name])
    for name in names:
        match = re.search(re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", result)
        if not match and name + "' does not depend on any axioms" not in result:
            raise ValueError("Missing axiom report for " + name)
        axioms = [a.strip() for a in match.group(1).split(",") if a.strip()] if match else []
        if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axiom for " + name)
        report["axioms"][name] = axioms
    report["result"] = "KERNEL_VERIFIED"
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
