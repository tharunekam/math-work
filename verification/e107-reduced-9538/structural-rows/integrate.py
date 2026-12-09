"""Splice the checked row proof into the exact soundness-repaired E107 candidate."""
import hashlib
import json
from pathlib import Path
import re
import sys

BASE_SHA256 = "5a9db4ba8135df80517132908af6dd0bc4ccb843da081ef8b9d3e1ecb9a409eb"
BASE_BLOB = "c697487d69177865c560a29af3eb16d7f6c00d43"
FRAGMENT_SHA256 = "3ed9d84ab9a3f6574daea723eb6f7705b96d72dde89c57202257857f404d5d7a"
old = (b"set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n"
       b"private theorem rows_checked :\n"
       b"    rows.all (fun r => r.ready && r.lits.all (fun p => p.1.OK)) = true := by decide +kernel\n")
sha = lambda x: hashlib.sha256(x).hexdigest()
blob = lambda x: hashlib.sha1(b"blob " + str(len(x)).encode() + b"\0" + x).hexdigest()

def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

base, directory = map(Path, sys.argv[1:])
source = base.read_bytes()
fragment = (Path(__file__).parent / "rows_checked-replacement.lean").read_bytes()
assert len(source) == 420064 and sha(source) == BASE_SHA256 and blob(source) == BASE_BLOB
assert sha(fragment) == FRAGMENT_SHA256 and source.count(old) == 1
prefix, suffix = source.split(old)
helpers = ["bounds", "row_ok", "from_after", "from_gap"]
for name in helpers:
    existing_name = b"Row\\.bounds" if name == "bounds" else name.encode()
    assert not re.search(rb"\b" + existing_name + rb"\b", source), name
    assert not re.search(rb"(?m)^namespace Row(?:\s|$)", source)
    assert len(re.findall(rb"(?m)^private (?:def|theorem) (?:Row\.)?" + name.encode() + rb"\b", fragment)) == 1, name
data = prefix + fragment + suffix
assert data.replace(fragment, old, 1) == source
assert data.count(b"private theorem rows_checked :") == source.count(b"private theorem rows_checked :") == 1
assert source.count(b"theorem OMA.solution :") == data.count(b"theorem OMA.solution :") == 1
assert data.splitlines()[0] == source.splitlines()[0]
assert b"decide +kernel" in fragment and b"native_decide" not in fragment and b"sorry" not in fragment
destination = directory / "candidate"
(destination / "proofs").mkdir(exist_ok=True, parents=True)
(destination / "proofs" / base.name).write_bytes(data)
base_manifest = json.loads((base.parent.parent / "manifest.json").read_bytes())
assert base_manifest["source_sha256"] == BASE_SHA256 and base_manifest["cases"] == 990
manifest = {**base_manifest, "source_sha256": sha(data), "bytes": len(data), "git_blob": blob(data),
            "base_source_sha256": BASE_SHA256, "stock_native": "full registered target pending",
            "replacement_theorem": "rows_checked", "replacement_sha256": FRAGMENT_SHA256}
write_json(destination / "manifest.json", manifest)
start = prefix.count(b"\n") + 1
write_json(directory / "integration.json", {
    "base_tree": "3935fc4eecb3f936c94afe0377067a10ad5eb781",
    "base_git_path": "verification/e107-reduced-9538/soundness-candidate/proofs/"+base.name,
    "base_sha256": BASE_SHA256, "base_git_blob": BASE_BLOB, "base_bytes": len(source),
    "original_lines": [start, start + old.count(b"\n") - 1], "removed_sha256": sha(old),
    "fragment_sha256": FRAGMENT_SHA256, "fragment_bytes": len(fragment),
    "prefix_sha256": sha(prefix), "prefix_bytes": len(prefix), "suffix_sha256": sha(suffix),
    "suffix_bytes": len(suffix), "inverse_recovers_exact_base": True,
    "new_private_helpers": ["Row.bounds", *helpers[1:]], "preexisting_qualified_helpers": [], "separate_field": "The trace solver has its own bounds structure projection; it does not belong to Row.",
    "candidate_sha256": sha(data), "candidate_git_blob": blob(data), "candidate_bytes": len(data),
    "solver_cases": manifest["cases"], "solver_trace_sha256": manifest["traces_sha256"],
    "input_and_output_registered_import": data.splitlines()[0].decode(),
    "solver_payloads_unchanged": True,
    "payload_evidence": "The entire byte suffix starting immediately after rows_checked matches the base. All solver tables and all 990 traces follow this position."})
print(len(data), sha(data), blob(data))
