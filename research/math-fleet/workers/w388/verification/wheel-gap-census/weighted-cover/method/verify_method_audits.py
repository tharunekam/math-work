"""Reject missing declarations and every nonstandard axiom in a successful rerun."""
import json
from pathlib import Path
import re
import sys

MODULES = {
    "WeightedCapacity": ("WheelWeightedCover", ["covered_mass_le", "excludes"]),
    "CertificateBarrier": ("WheelWeightedCover", ["mass_le_prime_times_cap", "strict_capacity_forces_reciprocal_budget"]),
    "DecisionLeafCount": ("WheelWeightedTree", ["leaves_cover_budget", "leaf_count_of_path_products"]),
    "PairClass": ("WheelPairClass", ["two_or_four", "no_three_in_class"]),
    "MatchingGap": ("WheelMatchingGap", ["certificate_sound", "actual_holes", "integral_obstruction",
                                          "double_fractional_cover", "all_weights_below_capacity"]),
}
root = Path(sys.argv[1])
result = {}
for name, (space, names) in MODULES.items():
    assert (root / (name + ".exit")).read_text().strip() == "0"
    actual = {}
    for line in (root / (name + ".jsonl")).read_text().splitlines():
        msg = json.loads(line)
        assert msg.get("severity") not in {"error", "warning"}, msg
        data = msg.get("data", "")
        axioms = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
        empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", data)
        if axioms:
            decl, text = axioms.groups()
            values = [a.strip() for a in text.split(",") if a.strip()]
        elif empty:
            decl, values = empty.group(1), []
        else:
            continue
        assert decl not in actual and set(values) <= {"propext", "Quot.sound", "Classical.choice"}
        actual[decl] = values
    assert set(actual) == {space + "." + tail for tail in names}, (name, actual)
    result[name] = actual
(root / "strict-axioms.json").write_text(json.dumps(result, indent=2) + "\n")
