"""Match independent original C00 lane verdicts to the later checked integration archive."""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile


H1_ZIP = "03a379aa263575145917d5eb1232d770363f6d5c4b8e24323dec13439f982c95"
C00_ZIP = "19200bfdf31b81be5548df833da7d5f78469cb5eb121eda31a5d2bfa594761dd"
C00_EXPORT = "f6e15a360a915dce1c4081fa2694ccef138f02e4bc2faea25cd220a84c2f0030"
PROOF = "05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c"
RUN = 47513623053
STOCK_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def member(z, suffix):
    paths = [key for key in z.namelist() if key == suffix or key.endswith("/" + suffix)]
    assert len(paths) == 1, suffix
    return z.read(paths[0])


def check(checks, integrated_zip):
    assert integrated_zip.stat().st_size == 234242 and sha(integrated_zip.read_bytes()) == H1_ZIP
    with zipfile.ZipFile(integrated_zip) as bundle:
        assert bundle.testzip() is None and len(set(bundle.namelist())) == len(bundle.namelist())
        root = json.loads(member(bundle, "full-H1-verdict.json"))
        raw = member(bundle, "sources/C00/receipt.json")
        region = json.loads(raw)
    assert root["verified"] and root["proof_commit"] == PROOF
    assert root["target"] == "W113Vega13.pentagonLightVega13" and set(root["axioms"]) == STOCK_AXIOMS
    assert root["regions"]["0"] == region
    assert (region["region"], region["run"], region["artifact_id"]) == (0, RUN, 15955691958)
    assert region["zip_sha256"] == "sha256:" + C00_ZIP and region["object_archive_sha256"] == C00_EXPORT
    assert region["target"] == "W113Vega13.C00.solved" and set(region["axioms"]) == STOCK_AXIOMS
    objects = region["verified_files"]
    sources = json.loads((checks / "C00-native-source-bindings.json").read_bytes())
    assert len(objects) == 697 and set(objects) == {n + ".olean" for n in sources["source_sha256"]}
    assert sources["original_lean_source_sha256"] == region["proof_source_sha256"]
    assert sources["registered_proof_commit"] == PROOF and sources["caller_run"] == RUN
    seen, endpoints, lanes = set(), set(), []
    for lane in range(8):
        data = (checks / f"C00-native-lane{lane}-object-readback.json").read_bytes()
        item = json.loads(data)
        assert item["run"] == RUN and item["lane"] == lane and item["proof_commit"] == PROOF
        assert item["source_archive_sha256"] == sources["registered_inputs_sha256"]
        assert item["source_monolith_sha256"] == region["proof_source_sha256"]
        for name, receipt in item["module_receipts"].items():
            key = name + ".olean"
            assert key not in seen and receipt["module"] == name and receipt["exit"] == 0
            assert receipt["source_sha256"] == sources["source_sha256"][name]
            assert receipt["outputs"] == {key: objects[key]}
            seen.add(key)
        leaves = set(item["endpoint_nodes"])
        assert len(leaves) == len(item["endpoint_nodes"]) == item["distinct_checked_endpoint_leaves"]
        assert not endpoints.intersection(leaves)
        endpoints.update(leaves)
        lanes.append({"lane": lane, "artifact": item["artifact"], "receipt_sha256": sha(data),
                      "modules": len(item["module_receipts"]), "endpoints": len(leaves)})
    assert len(seen) == 694 and len(endpoints) == 9428
    common = sorted(set(objects) - seen)
    assert common == ["H1Bridge.olean", "H1C00Contexts.olean", "H1Cell00.olean"]
    assert objects["H1Bridge.olean"] == "096b1d21e5e7c0601d6cfd7fba5edbc6f1dbf21c96bf431143051a6938cde9e5"
    return {"h1_original_zip_artifact": 15969735350, "h1_original_zip_sha256": H1_ZIP,
            "h1_original_run": RUN, "h1_original_job": 145844706118, "receipt_sha256": sha(raw),
            "c00_original_zip_artifact": 15955691958, "c00_original_zip_sha256": C00_ZIP,
            "c00_export_sha256": C00_EXPORT, "integrated_source_bound_objects": len(objects),
            "matched_separately_returned_leaf_objects": len(seen), "disjoint_endpoints": len(endpoints),
            "registered_source_sha256": sources["original_lean_source_sha256"],
            "remaining_aggregate_modules": {n: objects[n] for n in common}, "lanes": lanes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checks", type=Path)
    parser.add_argument("integrated_zip", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(check(args.checks, args.integrated_zip), indent=2, sort_keys=True) + "\n")
