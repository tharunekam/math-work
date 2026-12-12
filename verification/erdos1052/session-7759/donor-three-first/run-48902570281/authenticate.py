"""Authenticate the failed run without reclassifying its unsuccessful compile."""
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
SOURCE = "b4c8cc17dc777c87f0a3f9a59671a870b9af76f7"
PREFIX = "donor-three-first-7759/"
EXPECTED = "b5762d5a69199d3ec0fd23261ad11bfa9451213ed1f5de0fc484b77c194ea7a4"


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


archive = HERE / "original-artifact.zip"
assert identity(archive.read_bytes()) == {"bytes": 118571, "sha256": EXPECTED}
with zipfile.ZipFile(archive) as z:
    names = z.namelist()
    assert len(names) == len(set(names)) == 40
    assert all(not Path(n).is_absolute() and ".." not in Path(n).parts for n in names)
    assert z.testzip() is None
    receipt_bytes = z.read(PREFIX + "receipt.json")
    assert receipt_bytes == (HERE / "receipt.json").read_bytes()
    r = json.loads(receipt_bytes)
    assert r["status"] == "failed" and r["stock_verdict"] is None
    assert r["evidence_commit"] == SOURCE
    assert r["canonical_commit"] == "2f52d550c3075b4e38624fc69d743235682d3ccf"
    assert r["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert r["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in r["lean_version"]
    assert not r["objects"]
    assert len(r["commands"]) == 12
    assert [c["exit_code"] for c in r["commands"]] == [0] * 11 + [1]
    for c in r["commands"]:
        for stream in ("stdout", "stderr"):
            assert identity(z.read(PREFIX + c[stream])) == c[stream + "_identity"]
    assert r["commands"][-1]["label"] == "compile-DonorThreeFirst7759"
    diagnostic = z.read(PREFIX + r["commands"][-1]["stdout"])
    assert b"cannot import non-`module`" in diagnostic
    assert b"R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4" in diagnostic
    (HERE / "compile-DonorThreeFirst7759.stdout").write_bytes(diagnostic)
    bindings = {
        "DonorThreeFirst7759.lean": "lemmas/DonorThreeFirst7759.lean",
        "Signatures7759.lean": "verification/erdos1052/session-7759/donor-three-first/Signatures7759.lean",
        "inputs.json": "verification/erdos1052/session-7759/donor-three-first/inputs.json",
        "verify.py": "verification/erdos1052/session-7759/donor-three-first/verify.py",
    }
    source_bindings = {}
    for archived, path in bindings.items():
        committed = subprocess.check_output(["git", "show", SOURCE + ":" + path])
        assert z.read(PREFIX + archived) == committed
        source_bindings[path] = identity(committed)
    assert source_bindings[bindings["DonorThreeFirst7759.lean"]] == r["sources"][bindings["DonorThreeFirst7759.lean"]]
    assert source_bindings[bindings["Signatures7759.lean"]] == r["signatures"]
    assert source_bindings[bindings["inputs.json"]] == r["manifest"]
    assert source_bindings[bindings["verify.py"]] == r["driver"]
    for path, expected in r["canonical_sources"].items():
        assert identity(z.read(PREFIX + "canonical-source/" + path)) == expected
    assert identity(z.read(PREFIX + "oma_stage.lean")) == r["canonical_stager"]
    report = {
        "session": "sess-20261211-2243-7759",
        "run_id": 48902570281, "job_id": 150397084929, "artifact_id": 16584373665,
        "authentication": "passed", "native_verdict": "failed", "stock_verdict": None,
        "failure": "New module-style candidate cannot import the unchanged legacy-style canonical parent.",
        "proof_elaboration_reached": False,
        "source_commit": SOURCE,
        "archive": identity(archive.read_bytes()), "receipt": identity(receipt_bytes),
        "source_bindings": source_bindings,
        "command_exit_codes": {c["label"]: c["exit_code"] for c in r["commands"]},
        "authenticated_streams": 24, "canonical_sources": r["canonical_sources"],
        "fresh_candidate_objects": 0,
        "members": {n: identity(z.read(n)) for n in names},
    }
    (HERE / "authentication.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"authentication": "passed", "native_verdict": "failed", "members": len(names), "streams": 24}))
