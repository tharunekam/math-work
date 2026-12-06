"""Verify the general identities, exact wheel, and both endpoint prefixes on the pinned Lean toolchain."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASIC = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "BoundedMeissel": ["W844.BoundedMeissel." + name for name in
                       ("bounded_correct", "rough_count_eq_eval", "prime_count_balance")],
    "RoughRank": ["W844.RoughRank." + name for name in ("label_iff", "rough_card", "branch")],
    "PredecessorRanks": ["W844.PredecessorRanks." + name for name in
                          ("predecessorSum", "endpoint1_predecessors", "endpoint2_predecessors",
                           "endpoint1_of_rough", "endpoint2_of_rough")],
    "WeightedBlock": ["W844.WeightedBlock." + name for name in
                      ("transposePrefixes", "onePlane", "score_exact", "segmentScore", "Endpoint1.read_matches", "Endpoint1.signed_block", "Endpoint2.read_matches", "Endpoint2.signed_block")],
    "RowEvents": ["W844.RowEvents." + name for name in
                  ("sweep_correct", "from_zero", "two_factors_below_cut", "endpoint1_singles",
                   "endpoint1_products", "endpoint2_singles", "endpoint2_products")],
    "HardRows": ["W844.HardRows.endpoint1_row", "W844.HardRows.endpoint2_row"],
    "SignedStages": ["W844.SignedStages." + name for name in
                     ("sift_step", "expand", "collect_correct", "differences_sift", "exact_count", "cached_correct", "concrete512", "concrete4096")],
    "PrefixSlices": ["W844.PrefixSlices.weighted_correct"],
    "JoinedSlices": ["W844.JoinedSlices." + name for name in
                     ("prefix_merge", "difference_eq", "integrate_eq", "joined_correct",
                      "joined_weighted", "mixed_window", "unsorted_window")],
    "BalancedRank": ["W844.BalancedRank." + name for name in
                     ("cumulative_spec", "prefix_spec", "rank_spec", "sample_queries", "label_balance", "rough_query", "three_ranges")],
    "ShiftedCount": ["W844.ShiftedCount." + name for name in
                     ("align", "accumulated_eq", "countList_eq", "specification", "mixed_64")],
    "SegmentDonor": [],
    "SegmentedRank": ["W844.SegmentedRank." + name for name in
                      ("roughRank", "endpoint1_bounded_leaf", "endpoint2_bounded_leaf")],
    "Wheel30030": [],
    "InitialRoughRows": [f"W844.BoundedMeissel.InitialRows.Endpoint{i}.rough89" for i in (1, 2)],
}


def main():
    output = Path(sys.argv[1]).resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(Path.cwd()), env.get("LEAN_PATH", "")])
    summary = {"source_commit": os.environ["SOURCE_COMMIT"], "formal_conjectures": os.environ["FCPIN"],
               "mathlib": os.environ["MATHPIN"], "toolchain_sha256": os.environ["LEAN_ARCHIVE_SHA"],
               "lean": subprocess.check_output(["lean", "--version"], text=True).strip(), "modules": []}
    selected = sys.argv[2:] or list(TARGETS)
    for module in selected:
        declarations = TARGETS[module]
        source = Path(module + ".lean")
        strict = [] if module == "SegmentDonor" else ["-DwarningAsError=true"]
        cmd = ["lean", "-j1", "-M", "5200", *strict, "-o", module + ".olean", str(source)]
        start = time.monotonic()
        with (output / (module + ".stdout")).open("wb") as out, (output / (module + ".stderr")).open("wb") as err:
            rc = subprocess.run(cmd, env=env, stdout=out, stderr=err, check=False).returncode
        stdout = (output / (module + ".stdout")).read_text(encoding="utf-8", errors="replace")
        stderr = (output / (module + ".stderr")).read_text(encoding="utf-8", errors="replace")
        print(stdout, flush=True)
        print(stderr, file=sys.stderr, flush=True)
        record = {"module": module, "command": cmd, "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                  "exit": rc, "seconds": round(time.monotonic() - start, 2), "axioms": {}}
        summary["modules"].append(record)
        (output / "receipt.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        if rc:
            return rc
        for name in declarations:
            match = re.search(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^]]*)\]", stdout)
            if match:
                axioms = {i.strip() for i in match[1].split(",") if i.strip()}
            elif f"'{name}' does not depend on any axioms" in stdout:
                axioms = set()
            else:
                raise ValueError(f"missing axiom report for {name}")
            if not axioms <= BASIC:
                raise ValueError(f"unexpected axioms for {name}: {sorted(axioms - BASIC)}")
            record["axioms"][name] = sorted(axioms)
        (output / "receipt.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
