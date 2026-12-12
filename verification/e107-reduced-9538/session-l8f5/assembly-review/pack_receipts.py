#!/usr/bin/env python3
"""Preserve all original E107 raw receipts without extracting native objects.

Requires the independent audit to have completed. The outer ZIP and its eight
embedded ZIPs remain untouched. Native objects and large immutable Lean sources
remain there and are fully bound by full-inventory.json.gz. Every raw command
stream/receipt, all audit sources and the six contract/partition sources are
retained in this compact bundle.
"""
from __future__ import annotations
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile
import zipfile


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    root = args.root
    output = root / "authenticated"
    audit = json.loads((output / "audit.json").read_text())
    if audit["status"] != "AUTHENTICATED_INIT_ONLY_ASSEMBLY" or audit["provenance_bound"] is not True:
        raise ValueError("No complete independent audit")
    archive_path = root / "e107-assembly-48904753366-attempt1.zip"
    h = hashlib.sha256()
    with archive_path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    if archive_path.stat().st_size != audit["artifact"]["bytes"] or h.hexdigest() != audit["artifact"]["sha256"]:
        raise ValueError("Original ZIP changed after audit")
    bundle = output / "raw-text.tar.gz"
    members = {}
    omitted_sources = {"assembly": 0, "original": 0}
    source_manifest = json.loads((root / "inputs/inputs.json").read_text())
    source_rows = {row["module"]: row for row in source_manifest["modules"]}
    peer = json.loads((root / "peer-contract-review.json").read_text())
    keep_sources = {"sources/" + source_rows[row["module"]]["stage_path"] for row in peer["sources"]}
    keep_sources.add("sources/Audit7759.lean")
    suffixes = (".olean", ".olean.private", ".olean.server", ".ir")
    with bundle.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as tar:
            def put(name, data):
                if name in members:
                    raise ValueError("Duplicate compact-bundle member")
                data.decode("utf-8")  # Every retained input is actual textual data.
                item = tarfile.TarInfo(name)
                item.size, item.mode, item.mtime = len(data), 0o644, 0
                item.uid = item.gid = 0
                item.uname = item.gname = ""
                tar.addfile(item, io.BytesIO(data))
                members[name] = identity(data)
            with zipfile.ZipFile(archive_path) as outer:
                for name in sorted(outer.namelist()):
                    if name.startswith("original-artifacts/"):
                        with zipfile.ZipFile(io.BytesIO(outer.read(name))) as original:
                            shard = Path(name).stem
                            for inner in sorted(original.namelist()):
                                if inner.startswith("proof/base/") and inner.endswith(".lean") and not Path(inner).name.startswith("Audit3823"):
                                    omitted_sources["original"] += 1
                                elif not inner.endswith(suffixes):
                                    put("original-text/" + shard + "/" + inner, original.read(inner))
                    elif name.startswith("sources/") and name not in keep_sources:
                        omitted_sources["assembly"] += 1
                    elif not name.startswith("fresh-objects/"):
                        put("assembly-text/" + name, outer.read(name))
            for directory in ("api", "inputs"):
                for source in sorted((root / directory).iterdir()):
                    if source.is_file():
                        put("review-inputs/" + directory + "/" + source.name, source.read_bytes())
            put("review-inputs/peer-contract-review.json", (root / "peer-contract-review.json").read_bytes())
            put("review-inputs/peer-auditor-review.json", (root / "peer-auditor-review.json").read_bytes())
            put("review-inputs/audit_artifact.py", (root / "audit_artifact.py").read_bytes())
            put("review-inputs/pack_receipts.py", (root / "pack_receipts.py").read_bytes())
            put("review-inputs/initial-audit-failure-hidden-workflow-omissions.log",
                (output / "initial-audit-failure-hidden-workflow-omissions.log").read_bytes())
    manifest_bytes = (json.dumps(members, sort_keys=True, separators=(",", ":")) + "\n").encode()
    manifest = output / "raw-text-members.json.gz"
    manifest.write_bytes(gzip.compress(manifest_bytes, compresslevel=9, mtime=0))
    metadata = {
        "schema": "e107-l8f5-compact-text-receipt-bundle-v1",
        "source_artifact": audit["artifact"],
        "audit_receipt": identity((output / "audit.json").read_bytes()),
        "raw_text_bundle": identity(bundle.read_bytes()),
        "member_manifest_gzip": identity(manifest.read_bytes()),
        "member_manifest_uncompressed": identity(manifest_bytes),
        "member_count": len(members), "expanded_text_bytes": sum(x["bytes"] for x in members.values()),
        "preserved": "Every actual command stdout/stderr/resource stream, command/module/run receipt, checksum manifest, setup record and named audit source from the assembly and all eight original shards; six independently reviewed contract/partition sources; independently retrieved API/source inputs; initial hidden-workflow omission failure.",
        "other_proof_sources": {"omitted_from_this_compact_bundle": omitted_sources, "location": "Unmodified original ZIP and immutable Git paths/commits in inputs.json; every source byte identity remains in full-inventory.json.gz."},
        "native_objects": "No object payload was extracted or duplicated. All original binary payloads remain in the API-bound original ZIP; full-inventory.json.gz retains their exact bytes/SHA256/Git-blob identities.",
        "missing_original_zip_paths": sorted(audit["workflow_supplements"]),
        "supplements": "The two workflow files missing from the original ZIP are retained as separately retrieved review-inputs/inputs files; the ZIP/files.json are unchanged.",
        "canonical_parent_imported": False, "stock_verdict": None,
        "registered_target_accepted": False, "local_lean_execution": False,
    }
    (output / "bundle-summary.json").write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: metadata[key] for key in ("raw_text_bundle", "member_count", "expanded_text_bytes")}, sort_keys=True))


if __name__ == "__main__":
    main()
