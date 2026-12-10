"""Authenticate every file used to claim a complete Lean Hall mask.

The GitHub artifact digest is an input, not reconstructed from its contents.
The output carries the raw sources, stdout and receipts, each independently
hashed. The object files remain in the original Actions artifact.
"""
import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def archive(raw):
    return {"encoding": "gzip+base64", "bytes": len(raw), "sha256": sha(raw),
            "data": base64.b64encode(gzip.compress(raw, compresslevel=9, mtime=0)).decode()}


def authenticate(raw, digest, commit):
    assert sha(raw) == digest
    z = ZipFile(io.BytesIO(raw))
    assert len(z.namelist()) == len(set(z.namelist()))
    assert z.testzip() is None
    progress = json.loads(z.read("progress.json"))
    modules = json.loads(z.read("modules.json"))
    assert progress["worker_commit"] == commit and progress["mask"] == 4732
    assert progress["trace_sha256"] == sha(z.read("trace.tokens"))
    assert progress["trace_sha256"] == "d3ab86e302cd82d20e1542b9ae0f56891c8358bec2bcfdf1abaeecea843efd8f"
    assert progress["trace"]["models"] == 0
    if "trace.models" in z.namelist():
        assert not z.read("trace.models")
    assert len(modules) == 36
    assert len(modules) >= len(progress["verified"])
    records = {}
    sources = {}
    object_bytes = 0
    for i, row in enumerate(modules):
        name = row["module"]
        assert Path(name).name == name and name not in sources
        source = z.read(name + ".lean")
        assert sha(source) == row["sha256"]
        sources[name + ".lean"] = source.decode()
        if i >= len(progress["verified"]):
            continue
        completed = progress["verified"][i]
        assert completed["module"] == name and completed["sha256"] == row["sha256"]
        receipt = json.loads(z.read(name + ".json"))
        assert receipt["status"] == "VERIFIED"
        assert receipt["command"] == ["lean", "-o", name + ".olean", name + ".lean"]
        assert receipt["source_sha256"] == row["sha256"]
        assert receipt["lean"] == progress["compiler"]
        assert receipt["formal"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert receipt["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert all(set(ax) <= {"propext", "Quot.sound", "Classical.choice"}
                   for ax in receipt["axioms"].values())
        stdout = z.read(name + ".stdout")
        assert sha(stdout) == receipt["stdout_sha256"]
        assert name + ".olean" in receipt["objects"]
        for obj, expected in receipt["objects"].items():
            assert Path(obj).name == obj and obj.startswith(name + ".olean")
            blob = z.read(obj)
            assert sha(blob) == expected
            object_bytes += len(blob)
        records[name] = {"receipt": receipt, "stdout": stdout.decode(),
                         "exit_status": 0}
    if progress["status"] == "KERNEL_VERIFIED_FULL_HALL_MASK":
        assert len(records) == len(modules)
        assert set(records["HallM4732Join"]["receipt"]["axioms"]) == {
            "verifiedHall4732", "existsHall4732", "classify4732"}
    elif len(records) < len(modules):
        name = modules[len(records)]["module"]
        if name + ".stdout" in z.namelist():
            progress["first_unverified_output"] = z.read(name + ".stdout").decode()[-3000:]
    sources_raw = json.dumps(sources, sort_keys=True, ensure_ascii=False,
                             separators=(",", ":")).encode()
    assert sha(sources_raw) == "456f03cad16656729aa1c3ad4b4025ea86fab446db6216e509d25b17c59ce4d8"
    return {"session_id": "sess-20261210-0059-a615",
            "zip_sha256": digest, "zip_bytes": len(raw), "objects_authenticated_bytes": object_bytes,
            "progress": progress, "modules": modules, "records": records,
            "dependencies": json.loads(z.read("reused.json")),
            "sources_json": archive(sources_raw), "trace_tokens": archive(z.read("trace.tokens"))}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("zip", type=Path)
    p.add_argument("digest")
    p.add_argument("commit")
    p.add_argument("output", type=Path)
    args = p.parse_args()
    args.output.write_text(json.dumps(authenticate(args.zip.read_bytes(), args.digest.removeprefix("sha256:"),
                                                 args.commit), indent=2) + "\n")
