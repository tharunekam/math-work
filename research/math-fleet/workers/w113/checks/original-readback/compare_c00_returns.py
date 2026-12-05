"""Intersect the exact C00 leaves checked through the two independently returned Lean interfaces."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path

NATIVE_ARCHIVE = "514ce4a1474f50ae4ebd9855f4bb379842c7929c7afeba386043e4a57d4d5e94"
PHYSICAL_ARCHIVE = "c3ce79927af536523886d6ed0eace3e31520380dd862f4d3092e13363231e617"
INDEX_HASH = "dd7599826f3ef2407401c37198cc6baf65e50a53e51582f7f86e5e7502cbb866"
SOURCE_COMMIT = "05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c"


def checksum(data):
    return hashlib.sha256(data).hexdigest()


def compare(source_index, geometry, bindings, receipts):
    data = source_index.read_bytes()
    assert checksum(data) == INDEX_HASH
    index = json.loads(lzma.decompress(data))["0"]
    assert index["physical_archive_sha256"] == PHYSICAL_ARCHIVE
    sources = index["sources"]
    all_leaves = {n for file in sources.values() for n in file["leaf_nodes"]}
    assert len(all_leaves) == sum(len(v["leaf_nodes"]) for v in sources.values()) == 9428
    geometry_bytes = geometry.read_bytes()
    binding_bytes = bindings.read_bytes()
    assert checksum(geometry_bytes) == "dc2cf7a79871697bc1a0aa6669fd8b2efb1bc25776de23c2a7553cca3cf1f7de"
    assert checksum(binding_bytes) == "7a1287fb32604816abc51f9442506aa29674c55ec57f615d1c04ea5aeb35ae3d"
    native_sources = json.loads(binding_bytes)
    partition = json.loads(geometry_bytes)
    assert native_sources["registered_inputs_sha256"] == NATIVE_ARCHIVE
    assert partition["leaf_certificates_matched_verbatim"] == len(all_leaves)
    assert partition["maximum_copies_per_leaf"] == 1
    assert partition["uncovered_leaves"] == partition["overlapping_leaves"] == 0
    mono = native_sources["original_lean_source_sha256"]
    assert mono == partition["original_lean_sha256"]

    native, physical = set(), set()
    lane_receipts = []
    upstream_receipts = []
    modules = 0
    for path in sorted(receipts.glob("C00-native-lane*-object-readback.json")):
        raw = path.read_bytes()
        row = json.loads(raw)
        assert row["source_archive_sha256"] == NATIVE_ARCHIVE and row["source_monolith_sha256"] == mono
        assert row["proof_commit"] == SOURCE_COMMIT and row["run"] == 47513623053
        ids = set(row["endpoint_nodes"])
        assert ids <= all_leaves and ids.isdisjoint(native)
        assert len(ids) == row["distinct_checked_endpoint_leaves"]
        assert row["verified_leaf_modules"] == len(row["module_receipts"])
        assert all(r["exit"] == 0 and r["source_sha256"] == native_sources["source_sha256"][name]
                   for name,r in row["module_receipts"].items())
        modules += row["verified_leaf_modules"]
        native.update(ids)
        lane_receipts.append({"lane":row["lane"], "source_object_receipt_sha256":checksum(raw),
                              "archive_id":row["artifact"]["id"], "covered_nodes":len(ids)})
    proof_files = 0
    for path in sorted(receipts.glob("C00-lane[0-9][0-9]-*.json")):
        raw = path.read_bytes()
        row = json.loads(raw)
        assert row["original_archive_sha256"] == PHYSICAL_ARCHIVE
        for decision in row["decisions"]:
            if decision["decision"] != "accepted" or not decision["path"].startswith("proofs/"):
                continue
            source = sources[decision["source_sha256"]]
            assert source["path"] == decision["path"] and decision["exit"] == 0
            leaves = set(source["leaf_nodes"])
            assert leaves <= all_leaves and leaves.isdisjoint(physical)
            physical.update(leaves)
            proof_files += 1
        upstream_receipts.append({"lane":row["lane"], "original_verdict_receipt_sha256":checksum(raw),
                                  "archive_id":row["artifact"]["id"]})
    overlaps = sorted(native.intersection(physical))
    return {"cell":0, "native_proof_commit":SOURCE_COMMIT, "physical_source_commit":index["source_commit"],
            "physical_producer":47509014649, "native_producer":47513623053,
            "physical_source_archive_sha256":PHYSICAL_ARCHIVE, "native_source_archive_sha256":NATIVE_ARCHIVE,
            "common_source_lean_sha256":mono, "physical_source_index_sha256":INDEX_HASH,
            "verbatim_constituent_audit_sha256":checksum(geometry_bytes),
            "native_source_binding_sha256":checksum(binding_bytes),
            "total_endpoint_leaves":len(all_leaves), "returned_native_modules":modules,
            "returned_physical_proof_files":proof_files, "native_checked_leaves":len(native),
            "physical_officially_accepted_leaves":len(physical), "distinct_checked_by_both":len(overlaps),
            "intersection_node_ids":overlaps,"native_inputs":lane_receipts,"physical_inputs":upstream_receipts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("index","geometry","bindings","receipts","out"):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    result=compare(args.index,args.geometry,args.bindings,args.receipts)
    args.out.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(result["native_checked_leaves"], result["physical_officially_accepted_leaves"], result["distinct_checked_by_both"])
