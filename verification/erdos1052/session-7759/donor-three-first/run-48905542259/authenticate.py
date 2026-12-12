"""Authenticate the successful genuine-import support check, without a stock claim."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
SOURCE = "32355c44716fb294c5bd79569395b2b6380f1fbb"
PREFIX = "donor-three-first-7759/"
EXPECTED = "6e113eb82071deef9755768a3b783def3ba19121b4051dbeb261df4f0a1ebd82"
NAMES = {
    "DonorThreeFirst7759." + name
    for name in ["order_two_mod_three", "three_donor_valuation", "three_window_product_lt", "three_one_window_impossible", "registered_slice"]
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


archive = HERE / "original-artifact.zip"
assert identity(archive.read_bytes()) == {"bytes": 208765, "sha256": EXPECTED}
with zipfile.ZipFile(archive) as z:
    names = z.namelist()
    assert len(names) == len(set(names)) == 51
    assert all(not Path(n).is_absolute() and ".." not in Path(n).parts for n in names)
    assert z.testzip() is None
    receipt_bytes = z.read(PREFIX + "receipt.json")
    assert receipt_bytes == (HERE / "receipt.json").read_bytes()
    r = json.loads(receipt_bytes)
    assert r["status"] == "passed" and r["stock_verdict"] is None
    assert r["evidence_commit"] == SOURCE
    assert r["canonical_commit"] == "2f52d550c3075b4e38624fc69d743235682d3ccf"
    assert r["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert r["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in r["lean_version"]
    assert len(r["commands"]) == 16
    assert all(c["exit_code"] == 0 for c in r["commands"])
    assert len({c["label"] for c in r["commands"]}) == 16
    for c in r["commands"]:
        for stream in ("stdout", "stderr"):
            assert identity(z.read(PREFIX + c[stream])) == c[stream + "_identity"]
        if c["label"].startswith("compile-"):
            assert "-DwarningAsError=true" in c["command"] and "-DElab.async=false" in c["command"]
            assert z.read(PREFIX + c["stdout"]) == z.read(PREFIX + c["stderr"]) == b""
    assert {c["label"] for c in r["commands"] if c["label"].startswith("compile-")} == {"compile-DonorThreeFirst7759", "compile-signatures"}
    kernels = [c for c in r["commands"] if c["label"].startswith("kernel-")]
    assert {tuple(c["command"]) for c in kernels} == {("leanchecker", "-v", "DonorThreeFirst7759"), ("leanchecker", "-v", "Signatures7759")}
    assert all(c["LEAN_PATH"] == r["LEAN_PATH"] for c in kernels)
    assert set(r["objects"]) == {"DonorThreeFirst7759", "Signatures7759"}
    assert set(r["object_files"]) == {"DonorThreeFirst7759.olean", "Signatures7759.olean"}
    for path, expected in r["object_files"].items():
        assert identity(z.read(PREFIX + path)) == expected == r["objects"][path[:-6]]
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
    assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", z.read(PREFIX + "DonorThreeFirst7759.lean"))
    for path, expected in r["canonical_sources"].items():
        assert identity(z.read(PREFIX + "canonical-source/" + path)) == expected
    assert len(r["canonical_sources"]) == 5
    assert identity(z.read(PREFIX + "oma_stage.lean")) == r["canonical_stager"]
    for label, expected in [
        ("git-canonical", r["canonical_commit"]), ("git-evidence", SOURCE),
        ("git-formal", r["formal_commit"]), ("git-mathlib", r["mathlib_commit"]),
        ("git-parent-blob-1", "f7e1afa1db209db34aa8dbc480226de513d3d223"),
        ("git-parent-blob-2", "2a6e3fc814a5bf8c595a8280f555a7fdfa230ced"),
    ]:
        assert z.read(PREFIX + label + ".stdout").decode().strip() == expected
    axiom_text = z.read(PREFIX + "axioms.stdout").decode()
    matches = list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axiom_text))
    assert len(matches) == 5 and {m[1] for m in matches} == NAMES
    parsed = {m[1]: [s.strip() for s in m[2].split(",") if s.strip()] for m in matches}
    assert parsed == r["axioms"] and all(set(v) <= ALLOWED_AXIOMS for v in parsed.values())
    assert re.sub(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", "", axiom_text).strip() == ""
    report = {
        "session": "sess-20261211-2243-7759",
        "run_id": 48905542259, "job_id": 150407387157, "artifact_id": 16586182730,
        "authentication": "passed", "native_verdict": "passed", "stock_verdict": None,
        "scope": "Exact registered q=3,j=1 support slice over both genuine canonical imports; no root or registered-target acceptance.",
        "source_commit": SOURCE, "archive": identity(archive.read_bytes()), "receipt": identity(receipt_bytes),
        "source_bindings": source_bindings, "command_exit_codes": {c["label"]: c["exit_code"] for c in r["commands"]},
        "authenticated_streams": 32, "canonical_sources": r["canonical_sources"],
        "strict_compiles": 2, "independent_target_replays": 2, "axioms": parsed,
        "fresh_candidate_objects": r["object_files"],
        "members": {n: identity(z.read(n)) for n in names},
    }
    (HERE / "authentication.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"authentication": "passed", "native_verdict": "passed", "members": len(names), "streams": 32, "named_axioms": 5, "stock_verdict": None}))
