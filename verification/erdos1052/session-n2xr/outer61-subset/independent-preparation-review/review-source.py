#!/usr/bin/env python3
"""Independent byte and registered-scope audit; does not compile or modify source."""
from pathlib import Path
import collections
import datetime
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[2]
def hashes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
def require(ok, message):
    if not ok:
        raise SystemExit("FAIL: " + message)
original_path = WORK / "math-work/verification/session-n2xr/fleet/outer61-audit/snapshot/Subset61.lean"
candidate_path = WORK / "math-work/lemmas/E1052Outer61N2xr/Outer61Subset.lean"
original, candidate = original_path.read_bytes(), candidate_path.read_bytes()
original_hashes, candidate_hashes = hashes(original), hashes(candidate)
require(original_hashes == {"bytes":457494, "sha256":"2b09476db38312d3d2919c0f444b5205c4c10165fa9211e4e1a46447f8440d52", "git_blob":"1018955de219b5e505dde4a9f782dcdc01ff3a71"}, "original immutable identity")
require(candidate_hashes == {"bytes":457496, "sha256":"e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978", "git_blob":"89999144a3303ebbb0bb440a00663fa657407a03"}, "candidate immutable identity")
require(original.count(b"j<i") == 1, "unique original repair site")
offset = original.index(b"j<i")
require(offset == 279689 and original[:offset].count(b"\n") + 1 == 648, "repair location")
require(candidate == original[:offset] + b"j < i" + original[offset+3:], "only exact two-space insertion")
require(candidate[:offset] + b"j<i" + candidate[offset+5:] == original, "reverse recovers all original bytes")
old, new = original.decode("utf-8"), candidate.decode("utf-8")
old_lines, new_lines = old.splitlines(), new.splitlines()
row_pattern = re.compile(r"^private def c([0-9]+) := certify ([0-9]+)$", re.M)
old_rows, new_rows = row_pattern.findall(old), row_pattern.findall(new)
expected_rows = [(str(n), str(n)) for n in range(2926)]
require(old_rows == new_rows == expected_rows, "all ordered certificate rows c0..c2925 preserved")
old_row_bytes = "\n".join(m.group(0) for m in row_pattern.finditer(old)).encode()
new_row_bytes = "\n".join(m.group(0) for m in row_pattern.finditer(new)).encode()
require(old_row_bytes == new_row_bytes, "certificate row literal bytes")
array_pattern = re.compile(r"^private def (?:atoms|divisors|recordPage[0-9]+) : Array (?:ℕ|Nat) := #\[.*\]$", re.M)
old_arrays = "\n".join(array_pattern.findall(old)).encode()
new_arrays = "\n".join(array_pattern.findall(new)).encode()
require(old_arrays == new_arrays and len(new_arrays) > 200000, "record arrays and dictionaries preserved")
imports = [x for x in new_lines if x.startswith("import ")]
require(imports == [x for x in old_lines if x.startswith("import ")], "imports identical")
options = [x for x in new_lines if "set_option" in x]
require(options == [x for x in old_lines if "set_option" in x] and len(options) == 48, "all original resource options unchanged")
credits = new_lines[5:8]
require(credits == old_lines[5:8], "original attribution comment unchanged")
for name in ("TheBarLab", "W43", "W36", "W114", "W406"):
    require(name in "\n".join(credits), "credit " + name)
signature = "theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by"
require([x for x in old_lines if x.startswith("theorem OMA.solution")] == [signature], "original exact target signature")
require([x for x in new_lines if x.startswith("theorem OMA.solution")] == [signature], "candidate exact target signature")
require(new_lines[-2:] == [signature, "  exact MathFleet.W406.Outer61Rows.witness"], "final proof unchanged")
require("theorem witness : has 45 61 2 33554432 {13,19,43,61} := n28" in new_lines, "registered witness parameters")
forbidden = {x: len(re.findall(r"\b" + x + r"\b", new)) for x in ("sorry","admit","axiom","unsafe","native_decide")}
require(not any(forbidden.values()), "forbidden textual forms")
canonical = json.loads((HERE / "canonical-prerequisite.json").read_text())
parent = canonical["content"].encode("utf-8")
require(hashes(parent)["git_blob"] == canonical["git_blob"] == "a85f570615805b4f734d39b1c2969d3d8f81d114", "independently fetched canonical parent")
prerequisite_snapshot = (WORK / "math-work/verification/session-n2xr/fleet/outer61-audit/snapshot/RegisteredParent.lean").read_bytes()
require(prerequisite_snapshot == parent, "preserved parent equals independently fetched canonical blob")
parent_text = parent.decode()
require("def H2 : Prop :=\n  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1\n  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 45 61 2 33554432 {13,19,43,61} ∧" in parent_text, "exact canonical H2 witness state")
provenance = json.loads((HERE / "immutable-provenance.json").read_text())
require(provenance["claim"]["session_id"] == "sess-20261211-2304-n2xr", "owner")
require(provenance["claim"]["scopes"] == {"outer61_subset_syntax_repair_n2xr":"CLAIMED","outer61_subset_exact_stock_verification_n2xr":"CLAIMED"}, "owned scopes")
report = {
    "session_id":"sess-20261211-2304-n2xr", "reviewer":"submission_review",
    "reviewed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status":"PASS_SOURCE_IDENTITY_AND_SCOPE_ONLY_AWAITING_FULL_EXACT_STOCK",
    "claim_commit":provenance["claim_commit"], "claim_git_blob":provenance["claim_git_blob"],
    "original":original_hashes, "candidate":candidate_hashes,
    "only_edit":{"line":648,"byte_offset":offset,"from":"j<i","to":"j < i","added_bytes":2,"reverse_recovers_original_exactly":True},
    "certificate_rows":{"count":2926,"indices":"0..2925 inclusive, ordered, unique", "all_literals_identical":True,"block_sha256":hashlib.sha256(new_row_bytes).hexdigest()},
    "array_dictionary_bytes":{"declarations":len(array_pattern.findall(new)),**hashes(new_arrays),"identical":True},
    "attribution_comment":credits, "imports":imports, "signature":signature,
    "resource_option_lines":48, "resource_option_values":dict(collections.Counter(re.findall(r"set_option\s+(\w+\s+\d+)",new))),
    "all_resource_options_identical":True,"source_cap_bytes":524288,"headroom_bytes":524288-len(candidate),
    "zero_textual_forms":forbidden, "prerequisite":hashes(parent),
    "scope":"Only the registered H2 closed level-45 finite prime-61 witness with state (45,61,2,33554432,{13,19,43,61}); not full Erdős1052 and not the other parent branches.",
    "full_candidate_compiled_by_this_review":False,"mathematical_acceptance":False,"stock_launched_by_this_review":False,"remote_mutations":False,
    "limitations":["Exact byte preservation and zero textual forbidden forms do not establish a kernel proof.","The source's original resource options and certificate data are retained; only official exact-stock acceptance may establish PROVED.","A prior minimal lexical probe is not a full-source check, and the original failed run's first error was not retained in its short diagnostic tail."]
}
(HERE / "source-review.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
