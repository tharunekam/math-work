"""Verify the original hosted polynomial archive and preserve each genuine result."""
from hashlib import sha1, sha256
from io import BytesIO
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
EXPECTED_ARCHIVE = "9899d44b349025043f85927abcb7aa39fa957f023b8fdb9969049201f32fadbb"
EXPECTED_SOURCE = "7947e1282118eabaace4d3057884e9968a9e4372"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def git_blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def main():
    manifest = json.loads((ROOT / "parts.json").read_bytes())
    parts = []
    for part in manifest["parts"]:
        raw = (ROOT / part["path"]).read_bytes()
        assert len(raw) == part["bytes"], part["path"]
        assert sha256(raw).hexdigest() == part["sha256"], part["path"]
        assert git_blob(raw) == part["git_blob"], part["path"]
        parts.append(raw)
    raw = b"".join(parts)
    assert len(raw) == manifest["bytes"] == 2180779
    assert sha256(raw).hexdigest() == manifest["sha256"] == EXPECTED_ARCHIVE
    accepted, failed, blocked, audits = [], [], [], 0
    identities = []
    with zipfile.ZipFile(BytesIO(raw)) as archive:
        assert archive.testzip() is None
        names = archive.namelist()
        assert len(names) == len(set(names)) == 129
        runtime = json.loads(archive.read("runtime.json"))
        assert runtime["source_commit"] == EXPECTED_SOURCE
        assert runtime["kernel"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
        assert runtime["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert runtime["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert runtime["complete"] is False
        complete = json.loads(archive.read("proofs/complete.json"))
        contract = json.loads(archive.read("proofs/input-contract.json"))
        assert complete["complete"] is False and complete["exit"] == 1
        assert len(contract["modules"]) == len(complete["modules"]) == 27
        for module in contract["modules"]:
            name = module["name"]
            source = archive.read("proofs/sources/" + name + ".lean")
            assert git_blob(source) == module["blob"], name
            assert sha256(source).hexdigest() == module["sha256"], name
            record = complete["modules"][name]
            identity = {
                "name": name,
                "source_blob": module["blob"],
                "source_sha256": module["sha256"],
                "source_bytes": len(source),
                "exit": record["exit"],
            }
            if record["exit"] is None:
                blocked.append(name)
                identity["blocked_imports"] = record["blocked_imports"]
            else:
                detail_bytes = archive.read("proofs/" + name + ".json")
                detail = json.loads(detail_bytes)
                log = archive.read("proofs/" + name + ".log")
                assert detail["exit"] == record["exit"]
                assert detail["sha256"] == module["sha256"]
                assert "-DwarningAsError=true" in detail["command"]
                identity["receipt_sha256"] = sha256(detail_bytes).hexdigest()
                identity["stdout_sha256"] = sha256(log).hexdigest()
                if record["exit"] == 0:
                    accepted.append(name)
                    obj = archive.read("proofs/" + name + ".olean")
                    assert obj
                    assert sha256(obj).hexdigest() == detail["olean_sha256"]
                    assert len(detail["theorems"]) == module["expected_axiom_reports"]
                    assert all(set(axioms) <= STANDARD_AXIOMS for axioms in detail["theorems"].values())
                    assert b"warning:" not in log and b"error:" not in log
                    identity["olean_sha256"] = detail["olean_sha256"]
                    identity["theorems"] = detail["theorems"]
                    audits += len(detail["theorems"])
                else:
                    failed.append(name)
                    assert "proofs/" + name + ".olean" not in names
            identities.append(identity)
        assert len(accepted) == 21 and audits == complete["named_theorems"] == 76
        assert failed == ["BlockCanonical", "BlockWindow"]
        assert blocked == ["BlockPolynomial", "BlockImproved", "BlockCapped", "BlockThirty"]
        receipt = {
            "run": 47733484451,
            "job": 146348001332,
            "artifact": 16029697182,
            "worker": EXPECTED_SOURCE,
            "archive_bytes": len(raw),
            "archive_sha256": EXPECTED_ARCHIVE,
            "zip_crc": "all 129 entries verified",
            "runtime": runtime,
            "accepted_modules": accepted,
            "failed_modules": failed,
            "blocked_modules": blocked,
            "standard_axiom_reports": audits,
            "complete_polynomial_theorem": False,
            "modules": identities,
        }
    (ROOT / "verified.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "archive": EXPECTED_ARCHIVE,
        "accepted": len(accepted),
        "failed": failed,
        "blocked": blocked,
        "standard_axiom_reports": audits,
    }))


if __name__ == "__main__":
    main()
