#!/usr/bin/env python3
"""Build a deduplicated inventory from actual successful non-diagnostic requests."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
READ = lambda p: json.loads(p.read_bytes())
SHA = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
BASELINE = (47249685853, "hosted-lean-review-v4")


def inventory(runs):
    modules, names, evidence = {}, {}, []
    for run, packet in runs:
        original = (run, packet) == BASELINE
        root = ROOT / ("hosted-observations/lean-47249685853" if original else f"bridge-observations/{run}")
        recover = root if original else root / "recovered"
        raw = recover / "research-helper-receipt.json"
        r, v = READ(raw), READ(recover / "receipt-readback.json")
        request = ROOT / packet / "helper-request.json"
        q = READ(request)
        assert not q.get("diagnostic_only") and all("Prefix" not in m["name"] for m in q["modules"])
        assert r["helper_check_passed"] and r["research_helpers_only"] and r["axioms_allowed"]
        assert not any(r[k] for k in ("official_checked", "full_root_accepted", "publication_ready"))
        assert r["kernel_compile_success"] and r["pinned_inputs_verified"] and all(v["gates"].values())
        assert v["passed"] and v["run_id"] == run and v["receipt_sha256"] == SHA(raw)
        assert v["commit"] == r["evidence_commit"] and SHA(request) == r["request_sha256"]
        if not original:
            z = READ(root / "artifact-integrity.json")
            assert z["integrity_passed"] and z["exact_console_receipt_matches_artifact"]
            assert z["run_id"] == run and z["audit_scope"] == "all_modules"
            assert z["raw_receipt_sha256"] == SHA(raw) and z["all_successful_olean_hashes_match"]
        ledger = {m["module"]:m for m in r["compile_ledger"]["modules"]}
        req_names = [n for m in q["modules"] for n in m["declarations"]]
        assert len(req_names) == len(set(req_names)) == r["theorem_count"]
        assert set(req_names) == set(r["axioms"])
        for m in q["modules"]:
            key, sha = m["name"], m["sha256"]
            row = ledger[key]
            assert row["kernel_compile_success"] and row["source_sha256"] == sha
            assert key not in modules or modules[key]["source_sha256"] == sha, ("changed module", key)
            item = modules.setdefault(key, {"source_sha256":sha, "reports":len(m["declarations"]),
                                             "runs":[]})
            assert item["reports"] == len(m["declarations"])
            item["runs"].append(run)
            for name in m["declarations"]:
                assert name not in names or names[name] == key, ("namespace overlap", name)
                names[name] = key
        evidence.append({"run":run, "packet":packet, "head":r["evidence_commit"],
                         "raw_receipt_sha256":SHA(raw), "requested_reports":len(req_names)})
    return {"scope":"Only the listed fully accepted helper requests; overlapping declarations counted once.",
            "unique_reports":len(names), "unique_modules":len(modules), "modules":modules, "runs":evidence,
            "excluded":"Failed requests (including accepted dependency subsets), renamed diagnostic copies, and uncompiled sources.",
            "official_checked":False, "full_root_accepted":False, "publication_ready":False}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("additional", nargs="*", help="RUN_ID:hosted-packet folder for further actual successes")
    arg = p.parse_args()
    pairs = [BASELINE, (47297606184, "hosted-lean-cross-fold-v4"), (47299422591, "hosted-lean-q0-axis0-v1")]
    for spec in arg.additional:
        run, folder = spec.split(":", 1)
        assert folder.startswith("hosted-lean-") and "/" not in folder
        pairs.append((int(run), folder))
    assert len({r for r,_ in pairs}) == len(pairs)
    print(json.dumps(inventory(pairs), indent=2))
