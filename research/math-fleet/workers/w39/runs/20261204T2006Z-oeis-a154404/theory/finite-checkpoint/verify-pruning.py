import json
from pathlib import Path

from first_joint_wheel import profile


here = Path(__file__).resolve().parent
original = {int(p): r for p, r in json.loads((here/"weighted-joint-55.json").read_text()).items()}
receipt = json.loads((here/"pruned-joint-heights.json").read_text())
for expected in receipt["rows"]:
    cutoff = expected[1]
    selected = {p:r for p,r in original.items() if p<=cutoff}
    actual, _, _, _ = profile(selected, int(receipt["floor_N"]))
    row = [len(selected),max(selected),actual["bitlength_modulus"],actual["bitlength_n"],
           actual["surviving_pairs"],actual["surviving_distinct_rows"]]
    assert row == expected
print("All nine pruned-height rows matched.")
