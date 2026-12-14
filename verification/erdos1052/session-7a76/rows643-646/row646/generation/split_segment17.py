#!/usr/bin/env python3
"""Split only the failed segment17 using a complete literal midpoint.

Generated data stays untrusted. Two smaller kernel-decided transitions
compose through the unchanged exact residual interface.
"""

import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GEN = ROOT / "lemmas/E1052Session7a76/Row646"
OLD = ROOT / "repair17/original"
NAMESPACE = "E1052Session7a76.Row646"
MODULE = "lemmas.E1052Session7a76.Row646"
spec = importlib.util.spec_from_file_location("original_literal_emitter", ROOT / "generate_modules.py")
emitter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(emitter)
limits = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
credit = """/-!
Exact row646 split of the concretely failed original segment17.
Session: sess-20261214-0603-7a76.
Original search, numeric certificates, residual interface and adapter retain
their existing authorship. The midpoint is untrusted literal data; both
transitions require exact decide +kernel certificates of the full cursor.
-/
"""

data = json.loads((ROOT / "row646-midpoint17.json").read_text())
trace = json.loads((ROOT / "row646-cursors.json").read_text())
assert (data["row"], data["segment"], data["fuel"]) == (646, 17, 16)
midpoint = data["cursor"]
assert midpoint[0] and midpoint[1] == trace["cursors"][17][1] // 9 ** 16
assert trace["cursors"][18][1] == midpoint[1] // 9 ** 16
for name in ["Segment17.lean", "Final.lean"]:
    assert (GEN / name).read_bytes() == (OLD / name).read_bytes(), "Refusing to overwrite a changed candidate"
prior = json.loads((ROOT / "candidate-source-manifest.json").read_text())
assert all(hashlib.sha256((ROOT / item["path"]).read_bytes()).hexdigest() == item["sha256"] for item in prior["sources"])

(GEN / "Midpoint17.lean").write_text(
    f"import {MODULE}.Cursors\n\n" + credit +
    f"\nnamespace {NAMESPACE}\n\nopen H3ResidualF2f3\n\n" +
    "def cursor17mid : Cursor :=\n  " + emitter.cursor(midpoint) +
    f"\n\nend {NAMESPACE}\n")
for suffix, before, after in [("A", "cursor17", "cursor17mid"), ("B", "cursor17mid", "cursor18")]:
    (GEN / f"Segment17{suffix}.lean").write_text(
        f"import {MODULE}.Midpoint17\n\n" + credit +
        f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + limits + "\n" +
        f"theorem segment17{suffix.lower()} :\n" +
        "    checkSegment WitegSingleExceptions.filter 6553 53 .sixHoles\n" +
        f"      72057594037927936 16 {before} {after} = true := by decide +kernel\n\n" +
        f"end {NAMESPACE}\n")

(GEN / "Segment17.lean").write_text(
    f"import {MODULE}.Segment17A\nimport {MODULE}.Segment17B\n\n" + credit +
    f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" +
    "theorem segment17 : rowResidual cursor17 = rowResidual cursor18 := by\n  calc\n" +
    "    rowResidual cursor17 = rowResidual cursor17mid :=\n" +
    "      checkSegment_preserves_residual WitegSingleExceptions.filter 6553 53 .sixHoles\n" +
    "        72057594037927936 16 cursor17 cursor17mid segment17a\n" +
    "    _ = rowResidual cursor18 :=\n" +
    "      checkSegment_preserves_residual WitegSingleExceptions.filter 6553 53 .sixHoles\n" +
    "        72057594037927936 16 cursor17mid cursor18 segment17b\n\n" +
    f"end {NAMESPACE}\n")

final = (OLD / "Final.lean").read_text()
old_link = """    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 6553 53 .sixHoles
        72057594037927936 32 cursor17 cursor18 segment17"""
assert final.count(old_link) == 1
final = final.replace(old_link, "    _ = rowResidual cursor18 := segment17")
(GEN / "Final.lean").write_text(final)

paths = []
for item in prior["sources"]:
    if item["module"].endswith(".Segment17"):
        paths.extend(GEN / (name + ".lean") for name in ["Midpoint17", "Segment17A", "Segment17B"])
    paths.append(ROOT / item["path"])
assert len(paths) == 25
entries = []
for path in paths:
    source = path.read_bytes()
    rel = str(path.relative_to(ROOT))
    entries.append({"path": rel, "module": rel[:-5].replace("/", "."), "bytes": len(source),
                    "sha256": hashlib.sha256(source).hexdigest(),
                    "git_blob": hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()})
for old in prior["sources"]:
    if not old["module"].endswith((".Segment17", ".Final")):
        assert next(item for item in entries if item["path"] == old["path"]) == old
manifest = {
    "session_id": "sess-20261214-0603-7a76",
    "claim_commit": "519eaa088665e27a823dc4f9ac9895ecec625d18",
    "previous_candidate_commit": "084e604b6df703548e387a6c533425f8db8548c4",
    "status": "REVISED_CANDIDATE_KERNEL_GATES_PENDING",
    "scope": "Exact original row646 theorem triple; only failed segment17 split into two16-action equalities.",
    "failure_cause": "External signal9, unknown cause; neither explicit timeout nor sampled memory cap was reached.",
    "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
    "actions": 619,
    "fuel_plan": [32] * 17 + [16, 16] + [32, 32],
    "actual_actions_consumed": [32] * 17 + [16, 16, 32, 11],
    "midpoint_prefix_actions": 560,
    "midpoint_pending_count": len(midpoint[0]),
    "original_cursors_unchanged": True,
    "sources": entries,
}
(ROOT / "row646-split17-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({key: value for key, value in manifest.items() if key != "sources"}, indent=2))
