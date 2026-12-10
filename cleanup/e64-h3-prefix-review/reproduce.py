#!/usr/bin/env python3
"""Reproduce the proposed H3 diagnostic and candidate, not a Lean verdict."""
import hashlib, json, pathlib, sys
root = pathlib.Path(__file__).resolve().parent
r = json.loads((root / "receipt.json").read_text())
raw = pathlib.Path(sys.argv[1]).read_bytes()
def digest(x): return hashlib.sha256(x).hexdigest()
assert digest(raw) == r["source_sha256"]
s = raw.decode("utf-8")
for e in r["edits"]:
    assert s.count(e["old"]) == e["count"]
    s = s.replace(e["old"], e["new"])
marker = "namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21"
assert s.count(marker) == 1
suffix = marker + s.split(marker, 1)[1]
assert digest(suffix.encode()) == r["certificate_suffix_sha256"]
assert s.split(marker, 1)[1] == raw.decode().split(marker, 1)[1]
prefix = s.split(marker, 1)[0] + "\n#print axioms W402.LongestPath.Fixed.LocalCertificate.Capacity.actual_in_upper\n#print axioms W402.LongestPath.Fixed.LocalCertificate.Capacity.spanning_excluded\n#print axioms W402.LongestPath.Fixed.LocalCertificate.Capacity.spanning_named_excluded\n#print axioms W402.LongestPath.Fixed.LocalCertificate.ForcedWire.completed\n#print axioms W402.LongestPath.Fixed.LocalCertificate.ForcedWire.three_marks_check\n"
for name, text, key in [("Candidate.lean", s, "candidate_sha256"), ("PrefixDiagnostic.lean", prefix, "diagnostic_sha256")]:
    data = text.encode("utf-8")
    assert digest(data) == r[key]
    assert (root / name).read_bytes() == data
print("Exact source transformation and unchanged certificate suffix verified.")
