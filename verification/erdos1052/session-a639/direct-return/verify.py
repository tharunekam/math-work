"""Authenticate the historical direct-return proof packet; does not run Lean."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
ZIP_SHA256 = "4ffb1ff57ebb517e83c966639f2845935a3862f4040ed2a734e217919b04ce2d"
PINS = {
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "research_commit": "9629ea8d904558d630557669df69c6abff996400",
}
BLOBS = {
    "DirectReturnBounds": "6041b33eac975a7176ca3e715b20ff3b517043aa",
    "DirectReturnPrimeEndpoints": "073843b61401502e83fd50147be4793df38ef272",
    "DirectReturnLeast": "1e6718285cd2224e84e16c181168cf712201843c",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATIONS = {
    "DirectReturnPrimeEndpoints.prime18", "DirectReturnPrimeEndpoints.prime24",
    "DirectReturnLeast.level18", "DirectReturnLeast.level24",
}

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def main():
    archive = ROOT / "direct-return-48181592220.zip"
    assert sha256(archive.read_bytes()) == ZIP_SHA256
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == 9
        for name in z.namelist():
            assert (ROOT / "raw" / name).read_bytes() == z.read(name), name
    receipt = json.loads((ROOT / "raw/receipt.json").read_bytes())
    for key, value in PINS.items():
        assert receipt[key] == value, key
    assert receipt["version"] == "Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
    assert set(receipt["sha256"]) == set(BLOBS)
    for module, blob in BLOBS.items():
        source = (ROOT / "sources" / (module + ".lean")).read_bytes()
        assert sha256(source) == receipt["sha256"][module], module
        assert hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() == blob
        assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", source), module
        assert (ROOT / "raw" / (module + ".log")).read_bytes() == b"", module
        assert (ROOT / "raw" / (module + "-kernel.log")).read_text().strip() == "replaying " + module + " with --fresh"
        command = receipt["checks"][module]["command"]
        assert command[1:] == ["-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
        assert receipt["checks"][module + "-kernel"]["command"][1:] == ["--fresh", "-v", module]
    assert len(receipt["checks"]) == 7
    assert all(v["exit_code"] == 0 for v in receipt["checks"].values())
    assert set(receipt["axioms"]) == DECLARATIONS
    report = (ROOT / "raw/axioms.log").read_text()
    for declaration, axioms in receipt["axioms"].items():
        assert set(axioms) == AXIOMS
        assert "'" + declaration + "' depends on axioms: [propext, Classical.choice, Quot.sound]" in report
    run = json.loads((ROOT / "run-48181592220.json").read_bytes())
    assert run["id"] == 48181592220 and run["head_sha"] == PINS["research_commit"]
    assert run["status"] == "completed" and run["conclusion"] == "success"
    artifact = json.loads((ROOT / "artifact-metadata.json").read_bytes())["artifacts"][0]
    assert artifact["id"] == 16288645976
    assert artifact["digest"] == "sha256:" + ZIP_SHA256
    print("Authenticated exact archive, all 3 source blobs, 7 exit-zero stages, and 4 standard-axiom audits.")
    print("Finite research theorem verified; no registered root or upstream stock acceptance asserted.")

if __name__ == "__main__":
    main()
