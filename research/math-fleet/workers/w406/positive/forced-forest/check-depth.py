"""Compile the actual forty-three-level fuel obstruction and audit its dependencies."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def main(workspace):
    formal = workspace / "formal"
    results = workspace / "results"
    worker = workspace / "work/research/math-fleet/workers/w406/positive/prime61"
    donor = workspace / "stream-source/research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development"
    modules = [(donor / (name + ".lean"), "MathFleet/W114/" + name)
               for name in ("LocalRule", "OneStep", "WitnessDerives")]
    forced = worker.parent / "forced-forest"
    modules.append((worker / "HorizonFreePrice.lean", "MathFleet/W406/HorizonFreePrice"))
    modules.extend((forced / (name + ".lean"), "MathFleet/W406/" + name)
                   for name in ("NecessaryCutoff", "PrimeCertificates", "PathPrimes", "Depth42"))
    modules.extend((forced / "optimal-width" / (name + ".lean"), "MathFleet/W406/" + name)
                   for name in ("FirstSix", "RegisteredFuel"))
    commands = []
    report = {"scope": "Forty-three necessary levels at the prime-47 state and forty-four at the registered prime-43 state, with six forced immediate successors",
              "source_commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
              "donor_commit": "65636a5254d440b7e5af90fe02a3531c0cb5b653", "commands": commands}

    def run(arguments):
        child = subprocess.run(arguments, timeout=2400, cwd=formal, capture_output=True, text=True, encoding="utf-8")
        commands.append({"argv": arguments, "exit": child.returncode, "stdout": child.stdout, "stderr": child.stderr})
        (results / "depth42-native.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(child.stdout, child.stderr, flush=True)
        child.check_returncode()
        return child.stdout

    for source, module in modules:
        target = formal / (module + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source.read_bytes())
        output = ".lake/build/lib/lean/" + module + ".olean"
        (formal / output).parent.mkdir(parents=True, exist_ok=True)
        run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o", output, module + ".lean"])
    theorems = ["MathFleet.W406.ForcedPrice.horizonFree",
                "MathFleet.W406.ForcedForest.pricePacking",
                "MathFleet.W406.ForcedForest.mersennePrice",
                "MathFleet.W406.ForcedForest.cutoffFromBudget",
                "MathFleet.W406.PrimeCertificates.certify",
                "MathFleet.W406.UnavoidableDepth.minimumFuel",
                "MathFleet.W406.UnavoidableFirstRow.necessarySix",
                "MathFleet.W406.RegisteredFuel.necessaryFuel"]
    audit = "import MathFleet.W406.RegisteredFuel\n" + "".join("#print axioms " + n + "\n" for n in theorems)
    (formal / "AuditW406Depth42.lean").write_text(audit, encoding="utf-8")
    stdout = run(["lake", "env", "lean", "-DwarningAsError=true", "AuditW406Depth42.lean"])
    checked = {}
    for theorem in theorems:
        match = re.search(re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]", stdout)
        if match:
            axioms = [word.strip() for word in match.group(1).split(",") if word.strip()]
        elif theorem + "' does not depend on any axioms" in stdout:
            axioms = []
        else:
            raise ValueError("Missing native axiom report for " + theorem)
        if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axiom for " + theorem)
        checked[theorem] = axioms
    report.update({"result": "KERNEL_VERIFIED", "theorem_axioms": checked})
    (results / "depth42-native.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
