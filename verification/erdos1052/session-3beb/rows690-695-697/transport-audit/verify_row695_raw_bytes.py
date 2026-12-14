from pathlib import Path
import json, hashlib, zipfile, datetime

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[1]
INPUTS = json.loads((HERE / "remote-inputs.json").read_bytes())
ROOT_BINDINGS = json.loads((HERE / "row695-root-raw-blob-bindings.json").read_bytes())
PREFIX = "verification/erdos1052/session-3beb/rows690-695-697/runs/49239669704/row695/"
sha256 = lambda data: hashlib.sha256(data).hexdigest()
git_blob = lambda data: hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def main():
    remote = INPUTS["row695"]
    assert remote["tree"]["sha"] == "fc75738ce0d3a52443c6f84da4d2a312c0ab1205"
    assert remote["tree"]["truncated"] is False
    leaves = {item["path"]: item for item in remote["tree"]["tree"] if item["type"] == "blob"}
    manifest = {item["path"][len(PREFIX):]: item for item in remote["archive_manifest"]["files"]
                if item["path"].startswith(PREFIX)}
    assert len(leaves) == 273 and len(manifest) == 272
    assert set(leaves) == set(manifest) | {"archive-manifest.json"}
    roots = {item["path"]: item for item in ROOT_BINDINGS}
    assert len(roots) == 9
    actual_inventory = {item["path"]: item for item in remote["zip_authentication"]["members"]}
    old_inventory_json = json.loads((WORKSPACE / "audit/row695-run49239669704/zip-member-manifest.json").read_bytes())
    old_inventory = {item["path"]: item for item in old_inventory_json["members"]}
    archive = WORKSPACE / "audit/row695-run49239669704/artifact.zip"
    archive_bytes = archive.read_bytes()
    assert len(archive_bytes) == 4328900
    assert sha256(archive_bytes) == "59b5aa09dc07e8feb57e573363c01bd9901e8e3fcd27ee576cfc368e92b25e38"
    assert remote["api_metadata"]["artifact"]["digest"] == "sha256:" + sha256(archive_bytes)
    assert remote["api_metadata"]["artifact"]["size_in_bytes"] == len(archive_bytes)
    files, errors, cr_files = [], [], []
    text_files = {item["path"]: item for item in remote["text_transport_manifest"]["files"]}
    assert len(text_files) == 258
    zip_backed = 0
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == len(set(z.namelist())) == 330
        assert set(z.namelist()) == set(actual_inventory) == set(old_inventory)
        for name in z.namelist():
            raw = z.read(name)  # ZipFile verifies the raw member CRC on this read.
            for inventory in (actual_inventory, old_inventory):
                item = inventory[name]
                assert len(raw) == item["bytes"]
                assert sha256(raw) == item["sha256"]
                assert f"{z.getinfo(name).CRC:08x}" == item["crc32"]
                assert z.getinfo(name).compress_size == item["compressed_bytes"]
        for path, leaf in sorted(leaves.items()):
            assert leaf["mode"] == "100644" and leaf["type"] == "blob"
            if path.startswith("text/"):
                member = "results/" + path[len("text/"):]
                raw = z.read(member)
                expected_text = text_files[path[len("text/"):]]
                assert len(raw) == expected_text["bytes"]
                assert sha256(raw) == expected_text["sha256"]
                assert git_blob(raw) == expected_text["git_blob"]
                origin = "ZIP:" + member
                zip_backed += 1
            elif path.startswith("artifact-text/"):
                rest = path[len("artifact-text/"):]
                member = rest if rest.startswith("setup/") else "results/" + rest
                raw = z.read(member)
                origin = "ZIP:" + member
                zip_backed += 1
            else:
                assert path in roots
                digest = roots[path]
                raw = None
                origin = digest["source"]
            if raw is not None:
                digest = {"bytes": len(raw), "sha256": sha256(raw), "git_blob": git_blob(raw),
                          "CR": raw.count(b"\r"), "LF": raw.count(b"\n")}
            observed = {"path": path, "mode": leaf["mode"], "bytes": digest["bytes"],
                        "sha256": digest["sha256"], "git_blob": digest["git_blob"],
                        "CR": digest["CR"], "LF": digest["LF"], "raw_origin": origin}
            assert leaf["size"] == observed["bytes"], path
            assert leaf["sha"] == observed["git_blob"], path
            if path != "archive-manifest.json":
                expected = manifest[path]
                assert expected["bytes"] == observed["bytes"], path
                assert expected["sha256"] == observed["sha256"], path
                assert expected["git_blob"] == observed["git_blob"], path
            if observed["CR"]:
                cr_files.append(observed)
            files.append(observed)
    assert zip_backed == 264
    report = {
        "schema_version": 1, "session_id": "sess-20261214-0600-3beb",
        "reviewer": "/root/audit_prs", "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "row": 695, "original_archive_commit": "0b079b15deec78899472c37bf563a673b20aa65b",
        "original_archive_tree": remote["tree"]["sha"], "status": "ALL_RAW_BYTE_BINDINGS_MATCH",
        "remote_leaves": len(leaves), "manifest_listed_in_scope": len(manifest),
        "manifest_self_exclusion_explicit": True, "raw_zip_backed_files": zip_backed,
        "raw_blob_endpoint_metadata_files": len(roots), "zip_members_verified": 330,
        "all_crc_and_both_inventory_checks_passed": True, "artifact_sha256": sha256(archive_bytes),
        "all_modes": ["100644"], "files_with_CR": cr_files, "errors": errors,
        "files": files, "no_proof_execution": True, "no_source_changes": True,
        "correction_required": False,
        "scope_note": "Four manifest entries outside this archived subtree are excluded from this narrow leaf audit. Original archive history is unchanged.",
        "method": "Raw ZIP bytes and direct Git blob identities are authoritative; no read_text or newline normalization is used for archived payloads.",
        "verifier_sha256": sha256(Path(__file__).read_bytes())
    }
    (HERE / "row695-raw-byte-review.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
    print(json.dumps({k: v for k, v in report.items() if k != "files"}, indent=2))
if __name__ == "__main__":
    main()

