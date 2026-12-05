"""Check the W24 Actions archive against the frozen workflow and archived Lean module."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

SOURCE = "QueuePhysicalExactMean.lean"
HEADER = "WastlundQueuePhysicalExactMean."
REPAIRED = "363833db821a140d602e878fef4c7287578f6988e063ee9385dc88995e8fa73e"
DECLARATIONS = {"rowMean_sum", "costMean_sum", "rowMean_lower", "costMean_lower",
                "physical_deriv_at_zero", "registered_mean_lower", "registered_variance_rank"}
BASE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(raw):
    return sha256(raw).hexdigest()


def check(path, archive_digest):
    assert digest(path.read_bytes()) == archive_digest
    with ZipFile(path) as archive:
        assert archive.testzip() is None
        assert len(archive.namelist()) == len(set(archive.namelist()))
        manifest = json.loads(archive.read("modules.json"))
        canonical_manifest = json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()
        assert digest(canonical_manifest) == "e138d10a3b0b32cad2668d31d3ab5202a3478c5d24772fb9f78376348cbeaedf"
        receipt = json.loads(archive.read("receipt.json"))
        assert receipt["commit"] == "6692aa9b6d0280c31544e814e024f2af4e716348"
        assert receipt["run_id"] == "47518643940"
        assert receipt["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
        assert receipt["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert receipt["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert receipt["result"] == "standalone_compile_and_axiom_checks_passed"
        modules = {entry["name"] + ".lean": entry for entry in manifest}
        compiled = {Path(entry["path"]).name: entry for entry in receipt["modules"]}
        assert len(modules) == len(manifest) == len(compiled) == len(receipt["modules"]) == 120
        assert compiled.keys() == modules.keys()
        audited = set()
        for name, entry in modules.items():
            raw = archive.read(name)
            record = compiled[name]
            assert len(raw) == record["bytes"]
            assert digest(raw) == entry["sha256"] == record["sha256"]
            assert record["compile_exit"] == 0
            assert set(record["declarations"]) == set(entry["declarations"])
            for decl, audit in record["declarations"].items():
                assert decl not in audited
                audited.add(decl)
                assert audit["audit_exit"] == 0 and set(audit["axioms"]) <= BASE_AXIOMS
                assert decl.encode() in archive.read(decl + ".axioms.log")
        assert len(audited) == 57
        assert {HEADER + name for name in DECLARATIONS} == set(compiled[SOURCE]["declarations"])
        archived_source = Path(__file__).with_name(SOURCE).read_bytes()
        assert archive.read(SOURCE) == archived_source and digest(archived_source) == REPAIRED
        return digest(archive.read("receipt.json"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("published_sha256", help="Digest shown for the GitHub Actions artifact")
    args = parser.parse_args()
    print("Verified 120 input modules and 57 kernel audits; receipt SHA-256",
          check(args.archive, args.published_sha256))
