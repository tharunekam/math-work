"""Stage immutable longest-path source and the graph realization lemmas."""
from pathlib import Path
import hashlib
import json
import sys

root = Path(__file__).resolve().parents[3]
directory = Path(sys.argv[1]).resolve()
harness = directory / "local-balls"
harness.mkdir(parents=True, exist_ok=True)
modules = [
    ("LongestPath", "longest-path/LongestPath.lean", "0a567209df86977db7c2c46e3525842af4a540db", [],
     ["exists_longest", "Longest.of_same_length", "Longest.endpoint_neighbor", "Longest.rotate", "Longest.reversed"]),
    ("PathPhysical", "longest-path/complete/PathPhysical.lean", "a384d2a88e04a837b09e9b36917d95cbb06426b5", ["LongestPath"],
     ["deficient_alternatives", "two_is_exception", "at_most_two_marks", "exposed_neighbor_named", "Named.pull", "Named.longest_order"]),
    ("EndpointMasks", "physical-replay/EndpointMasks.lean", "fa6ad6d59bf0e3a9de9d04a9b16d73f824ac8fe0", [],
     ["W402.EndpointMasks.member_unionMasks", "W402.EndpointMasks.endpoints_iff"]),
    ("EndpointCycles", "physical-replay/EndpointCycles.lean", "92553571d3febab6a2e00b209fabc20229e54912", ["EndpointMasks"],
     ["W402.EndpointMasks.contains_cycle_of_hit", "W402.EndpointMasks.forbiddenEndpoints_sound"]),
    ("DiagramChecks", "longest-path/complete/DiagramChecks.lean", "3f5e36fb74a60c598ac7049939fda979e9c47376", ["PathPhysical"],
     ["Diagram.real_of_embedding", "Diagram.longest_of_checkPath", "Diagram.no_unnamed_endpoint_neighbor"]),
    ("DiagramEdges", "longest-path/complete/DiagramEdges.lean", "fc34237d94789d90c59e608c8cc26e31803adcef", ["DiagramChecks", "EndpointCycles"],
     ["Diagram.mem_neighbors", "Diagram.real_target_survives_cycles", "Diagram.known_subset_neighbors",
      "Diagram.degree_after_edge", "neighbor_cap_of_witness"]),
]
manifest = {}
for name, path, blob, dependencies, declarations in modules:
    content = (root / path).read_bytes()
    header = b"blob " + str(len(content)).encode() + b"\0"
    if hashlib.sha1(header + content).hexdigest() != blob:
        raise ValueError(f"Unexpected immutable source for {name}")
    (directory / (name + ".lean")).write_bytes(content)
    manifest[name] = {"path": name + ".lean", "sha256": hashlib.sha256(content).hexdigest(),
                      "imports": dependencies, "exports": [d if d.startswith("W402.") else "W402.LongestPath." + d for d in declarations]}
checker = (root / "local-balls/verify_modules.py").read_bytes()
if hashlib.sha256(checker).hexdigest() != "88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94":
    raise ValueError("Checker identity")
(harness / "verify_modules.py").write_bytes(checker)
(harness / "kernel-inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")
