"""Reconstruct and CRC-check the byte-exact original successful Actions archive."""
from hashlib import sha1, sha256
from pathlib import Path
from zipfile import ZipFile
import json
import tempfile

area = Path(__file__).resolve().parent
manifest = json.loads((area / "parts-manifest.json").read_bytes())
assert manifest["complete"] and manifest["original_run"] == 47722743205
whole = sha256()
total = 0
with tempfile.TemporaryFile(dir=area) as archive:
    for index, part in enumerate(manifest["parts"]):
        assert part["index"] == index
        raw = (area / part["path"]).read_bytes()
        assert len(raw) == part["bytes"] and sha256(raw).hexdigest() == part["sha256"]
        assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == part["git_blob"]
        whole.update(raw)
        total += len(raw)
        archive.write(raw)
    assert total == manifest["original_bytes"] and whole.hexdigest() == manifest["original_sha256"]
    archive.seek(0)
    with ZipFile(archive) as original:
        assert original.testzip() is None
        kernel = json.loads(original.read("kernel.json"))
        assert kernel["exit"] == 0 and len(kernel["modules"]) == 50
        for module in kernel["modules"]:
            name = module["name"].replace(".", "/")
            assert module["exit"] == 0
            assert sha256(original.read("objects/" + name + ".olean")).hexdigest() == module["object_sha256"]
            assert sha256(original.read(module["name"] + ".log")).hexdigest() == module["stdout_sha256"]
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        assert len(kernel["axioms"]) == 29
        assert all(set(axioms) <= allowed for axioms in kernel["axioms"].values())
print(json.dumps({"archive_sha256": whole.hexdigest(), "bytes": total,
                  "parts": len(manifest["parts"]), "crc": "verified",
                  "source_run": manifest["original_run"], "accepted_modules": 50,
                  "standard_axiom_reports": 29}))
