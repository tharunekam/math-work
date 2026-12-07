"""Stage exact standalone checker inputs from the complete registered candidate."""
from pathlib import Path
import hashlib
import json
import sys

worker = Path(__file__).resolve().parents[1]
stage = Path(sys.argv[1]).resolve()
harness = stage / "local-balls"
harness.mkdir(parents=True, exist_ok=True)
candidate = (worker / "unseeded-pair/memo/positive-subgraphs/placement-guides/prefix-selection/rank-wire/viable-targets/candidate.lean").read_bytes()
if hashlib.sha256(candidate).hexdigest() != "bb3147fb2968dee1e64178b2c6fdb719271a67f21d286e20ac61896bca4f5fae":
    raise ValueError("unexpected full H1 source")
text = candidate.decode()
regions = []
for title in ["unionMasks", "eraseTarget", "withoutBits"]:
    marker = "namespace W402.EndpointMasks\n\ndef " + title
    if text.count(marker) != 1:
        raise ValueError("ambiguous original region: " + title)
    start = text.index(marker)
    end = text.index("end W402.EndpointMasks\n", start) + len("end W402.EndpointMasks\n")
    regions.append(text[start:end])
exports = ["W402.EndpointMasks." + name for name in
           ["pruneRows_removed", "pruneRanks_removed", "pruneFifteen_removed", "pruneRowCycles_removed"]]
core = ("import Init\n\n" + "\n".join(regions) + "\n"
        + "".join("#print axioms " + name + "\n" for name in exports)).encode()
longest = (worker / "longest-path/LongestPath.lean").read_bytes()
longest_exports = ["W402.LongestPath." + name for name in ["exists_longest", "Longest.of_same_length",
                   "Longest.endpoint_neighbor", "Longest.rotate", "Longest.reversed"]]
items = [
    ("AvailableTargets", core, exports, "9c55af9bef76d03c612279f3116a779b8cc3495fcd51967459f37b2e4a485dfc"),
    ("LongestPath", longest, longest_exports, "8274be4df13ecd13ddb2123e8e2509b65fa7f477461d5e2b4b3adfea046d34c8"),
]
manifest = {}
for name, source, decls, sha in items:
    if hashlib.sha256(source).hexdigest() != sha:
        raise ValueError("standalone source differs: " + name)
    dest = name + ".lean"
    (stage / dest).write_bytes(source)
    manifest[name] = dict(path=dest, sha256=sha, imports=[], exports=decls)
checker = (worker / "local-balls/verify_modules.py").read_bytes()
if hashlib.sha256(checker).hexdigest() != "88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94":
    raise ValueError("checker changed")
(harness / "verify_modules.py").write_bytes(checker)
(harness / "kernel-inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")
