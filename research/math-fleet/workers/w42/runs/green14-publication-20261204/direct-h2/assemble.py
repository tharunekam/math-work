import hashlib
import json
from pathlib import Path


base = Path(__file__).resolve().parent
manifest = json.loads((base / "inputs/manifest.json").read_text())
sources = {}
for row in manifest:
    raw = (base / "inputs" / f"{row['seq']}.lean").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\x00" + raw).hexdigest() == row["git_blob"]
    sources[row["seq"]] = raw.decode()

parent = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2"
canonical = "OMA.R_" + parent.replace(".", "_")
split_namespace = canonical + "_H2_R1"
local_split = "OMA.W315Gap112Cases"
common = "OMA.W315Gap112Certificate"
reduction = sources[11232]
assert reduction.count(split_namespace) == 2
reduction = reduction.replace(split_namespace, local_split)
parts = [reduction.rstrip(), ""]
shared_body = None
shared_note = None
for seq, case, heap in [(11177, 1, 9), (11178, 2, 21), (11179, 3, 45), (11180, 4, 46)]:
    source = sources[seq]
    old_tag = f"OMA.W315Gap112Heap{heap}"
    head, body = source.split("namespace " + old_tag + "\n")
    assert head.splitlines()[:2] == ["import " + split_namespace.replace("OMA.", "OMAReductions."), "import Mathlib"]
    note = head[head.index("/-!"):].strip()
    body, rest = body.split("end " + old_tag + "\n")
    assert rest == f"theorem OMA.solution : {split_namespace}.H{case} := {old_tag}.endpointCase\n"
    prefix, tail = body.split("private def splitHint", 1)
    if shared_body is None:
        shared_body, shared_note = prefix, note
        parts.extend([note, "namespace " + common, prefix.strip(), ""])
    else:
        assert prefix == shared_body and note == shared_note
    parts.extend([f"namespace Heap{heap}", "", ("private def splitHint" + tail).rstrip(), "", f"end Heap{heap}", ""])
parts.extend([
    "end " + common,
    "",
    f"theorem OMA.solution : {canonical}.H2 :=",
    f"  {local_split}.main",
    *[f"    {common}.Heap{heap}.endpointCase" for heap in [9, 21, 45, 46]],
    "",
])
candidate = "\n".join(parts).encode()
assert len(candidate) <= 524288
target = base / "proofs" / (parent + ".H2.lean")
target.write_bytes(candidate)
print(json.dumps({
    "path": str(target), "bytes": len(candidate), "sha256": hashlib.sha256(candidate).hexdigest(),
    "git_blob": hashlib.sha1(b"blob " + str(len(candidate)).encode() + b"\x00" + candidate).hexdigest(),
    "shared_bytes_per_source": len(shared_body.encode()),
}, indent=2))
