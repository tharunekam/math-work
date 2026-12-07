"""Stage the longest-path interpretation, exact finite ground decisions and public bridge."""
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
    ("DiagramChildren", "longest-path/complete/DiagramChildren.lean", "323205dd320428077ca7b48fae8b1170d24bd0d6", ["DiagramChecks"], ["W402.LongestPath.Diagram.real_confirmTwo","W402.LongestPath.Diagram.real_addOld","W402.LongestPath.Diagram.real_addFresh"]),
    ("PathCoverage", "longest-path/complete/PathCoverage.lean", "63e7e6a0c428a2fe63bd03c395fb897c5820a28f", ["DiagramEdges","DiagramChildren"], ["W402.LongestPath.Diagram.children_cover","W402.LongestPath.exists_bounded_longest","W402.LongestPath.real_pathDiagram"]),
    ("PhysicalRules", "longest-path/complete/PhysicalRules.lean", "d1f800ce163c1ce6943648fc21f29e54d46698bd", ["PathCoverage"], ["W402.LongestPath.Diagram.known_degree_le","W402.LongestPath.Diagram.markTest_of_two","W402.LongestPath.Diagram.no_quota_reject_of_adj","W402.LongestPath.contradiction_of_checked_roots"]),
    ("PathExpansion", "longest-path/complete/PathExpansion.lean", "fbaefcb66669ecb25568f343ecf884b56a8764c3", ["PhysicalRules"], ["W402.LongestPath.Diagram.cover_exposed_endpoint","W402.LongestPath.Diagram.eligible_of_actual","W402.LongestPath.Diagram.expansion_covers"]),
    ("MemoProof", "unseeded-pair/memo/MemoProof.lean", "8e0a7c218d26f1d150703369c228b39c9e2d0370", [], ["W402.MemoProof.Cache.get_safe","W402.MemoProof.Cache.put_safe","W402.MemoProof.Program.visit_sound"]),
    ("PathMemo", "longest-path/complete/PathMemo.lean", "14144bf210bcc9df35626c854b825cfb0fd0706f", ["MemoProof","PathExpansion"], ["W402.LongestPath.split_shape","W402.LongestPath.not_real_of_visit","W402.LongestPath.contradiction_of_complete_wire"]),
    ("SmallWire", "longest-path/complete/SmallWire.lean", "46f25d8dfc48fdb009518ce53a253303f89c3c74", ["PathMemo"], ["W402.LongestPath.SmallWire.checked3","W402.LongestPath.SmallWire.checked4","W402.LongestPath.SmallWire.checked5","W402.LongestPath.SmallWire.checked6","W402.LongestPath.SmallWire.checked7","W402.LongestPath.SmallWire.checked8","W402.LongestPath.SmallWire.checked9","W402.LongestPath.SmallWire.checked10"]),
    ("EdgeMinimal", "edge-minimal/EdgeMinimal.lean", "49ed1cebe1d24f212fc66e333bc1ee677c7f1820", [], ["W402.EdgeMinimal.exists_tight_spanning","W402.EdgeMinimal.independent_high_vertices"]),
    ("MinimalDegreeReduction", "unseeded-pair/memo/MinimalDegreeReduction.lean", "c8503a0d8e4f8d04c943f0c027f95edc41c95c1b", [], ["W402.suffice_two_nonadjacent"]),
    ("PathFinal", "longest-path/complete/PathFinal.lean", "799bd6b91f4e2588b0a57d12f1de5e9509b0c669", ["PathMemo","MinimalDegreeReduction","EdgeMinimal"], ["W402.LongestPath.bounded_two_defects_of_wire"]),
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
