"""Build the concrete six-critical declarations with the exact Lean release."""
import json
import os
import re
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
base = here.parent.parent / "support-twelve-census" / "core-obstruction-audit"
lean = os.environ.get("LEAN", "lean")
version = check_output([lean, "--version"], text=True)
assert "4.33.1" in version and "819816b2" in version
receipt = json.loads((here / "critical-native.json").read_text())
with TemporaryDirectory() as tmp:
    out = Path(tmp)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
    def build(source):
        result = run([lean, "-j1", "-DElab.async=false", "--root", str(source.parent),
                      "-o", str(out / source.with_suffix(".olean").name), str(source)],
                     env=env, capture_output=True, text=True, check=True)
        audits = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        for audit in audits:
            assert set(audit.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        return audits
    for name in ("CoreObstructions", "CoreNormalized", "CoreWitnessSound",
                 "CoreDeletionCode", "CoreCriticality"):
        build(base / (name + ".lean"))
    for i, row in enumerate(receipt["modules"]):
        build(base / f"Neg{i:02}.lean")
        build(base / f"Del{i:02}.lean")
        assert row["module"] == f"Exact{i:02}"
        assert len(build(here / f"Exact{i:02}.lean")) == 1
        print(row["module"], "passed", flush=True)
