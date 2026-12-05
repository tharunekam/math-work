"""Check the complete set of requested declarations and every axiom emitted by Lean."""
import hashlib
import json
from pathlib import Path
import re
import sys

EXPECTED = {
    "CanonicalEndpoints": ("WheelBoundary", ["canonical_attainment", "no_larger", "maximal_avoids_boundaries", "maximal_width_is_odd", "maximal_three_center_iff", "restrictions_at_189"]),
    "AdmissibleIncrement": ("WheelAdmissible", ["admissible_of_residual", "at_most_residual", "patch", "canonical_increment"]),
    "BlockIncrements": ("WheelAdmissible", ["block_increment", "exists_large_increment"]),
    "PeriodicIncrements": ("WheelAdmissible", ["admissible_period", "exists_sparse_period", "minDiameter_attained", "diameter_totient", "period_gain", "syndetic_large_jumps"]),
    "SinglePrimePhase": ("WheelBoundary", ["canonical_four_of_three"]),
    "PhaseSixteen": ("WheelPhase", ["patch_two_sides", "canonical_sixteen_of_phase_two"]),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(root):
    receipts = {}
    for module, (space, names) in EXPECTED.items():
        assert (root / (module+".exit")).read_text().strip() == "0"
        log = (root / (module+".log")).read_bytes()
        got = {}
        for line in log.decode().splitlines():
            msg = json.loads(line)
            assert msg.get("severity") not in {"error", "warning"}, msg
            data = msg.get("data", "")
            hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
            empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", data)
            if hit:
                name, axioms = hit.groups()
                values = [a.strip() for a in axioms.split(",") if a.strip()]
            elif empty:
                name, values = empty.group(1), []
            else:
                continue
            assert name not in got and set(values) <= ALLOWED, (name, values)
            got[name] = values
        assert set(got) == {space + "." + name for name in names}, (module, got)
        receipts[module] = {"exit": 0, "argv": (root / (module+".command")).read_text().strip(),
                            "compiler_log_sha256": hashlib.sha256(log).hexdigest(), "axioms": got}
    result = {"status": "ACCEPTED", "commit": (root/"source-commit.txt").read_text().strip(),
              "formal_conjectures": (root/"formal-commit.txt").read_text().strip(),
              "lean_version": (root/"lean-version.txt").read_text().strip(), "modules": receipts}
    (root/"strict-verdict.json").write_text(json.dumps(result, ensure_ascii=False, indent=2)+"\n")
    print("ACCEPTED:", sum(len(m["axioms"]) for m in receipts.values()), "exact declarations")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
