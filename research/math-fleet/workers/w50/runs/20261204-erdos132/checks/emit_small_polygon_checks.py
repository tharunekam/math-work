"""Emit 70 independently kernel-checkable finite sector certificates and their aggregate."""
import argparse
import json
from pathlib import Path


def generate(packet, output):
    table = json.loads((packet / "certificates/polygon/small-ring-witnesses.json").read_text())
    strata = table["strata"]
    if len(strata) != 70 or sum(len(s["witnesses"]) for s in strata) != 3194:
        raise ValueError("incomplete small polygon table")
    output.mkdir(parents=True, exist_ok=True)
    header = """import SmallRingGrade

namespace Erdos132.SmallRingCases
open Erdos132.SmallRingGrade Erdos132.SmallRingWitnessData

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
"""
    for index, s in enumerate(strata):
        n, m = s["orders"]
        body = header + f"""
/-- Orders {n} and {m}, parity {s['phase']}, all {len(s['witnesses'])} first collisions. -/
theorem case{index} : grade stratum{index} = true := by decide

end Erdos132.SmallRingCases
#print axioms Erdos132.SmallRingCases.case{index}
"""
        (output / f"SmallRingCase{index}.lean").write_text(body)
    imports = "\n".join(f"import SmallRingCase{i}" for i in range(len(strata)))
    chain = " && ".join(f"grade stratum{i}" for i in range(len(strata)))
    # List.all is right recursive, as is Bool.and.
    code = imports + f"""

namespace Erdos132.SmallRingCases
open Erdos132.SmallRingGrade Erdos132.SmallRingWitnessData

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem all_checked : strata.toList.all grade = true := by
  change ({chain} && true) = true
  simp only [{','.join('case'+str(i) for i in range(len(strata)))},Bool.true_and]

end Erdos132.SmallRingCases
#print axioms Erdos132.SmallRingCases.all_checked
"""
    (output / "SmallRingAllCases.lean").write_text(code)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.packet, args.output)
