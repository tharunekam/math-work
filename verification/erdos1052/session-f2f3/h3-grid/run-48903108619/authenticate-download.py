#!/usr/bin/env python3
"""Authenticate an original GitHub checkpoint ZIP and retain its raw bundle.

This wrapper checks transfer and provenance only. The unchanged ced9 collect.py
performs proof, kernel, axiom, and exact-row authentication separately.
"""
import argparse
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import tarfile
import urllib.request
import zipfile

RUN = 48903108619
ATTEMPT = 1
HEAD = "9eee0c6a668a7fce60dcb20dd825661bd184fa5c"
SOURCE = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
MANIFEST = "bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04"
REQUEST = "d555537ab9bc18832842e6badd56e0614680971aee244bf5ff28979d938e2357"
HARNESS = "edc1a7def0265141d1aa27c6a5b3159e842890af9d3bb407d96e250808d98045"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.read_bytes() == data, "existing evidence differs: " + str(path))
        return
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(data)
    os.replace(temporary, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata", required=True)
    parser.add_argument("--artifact-id", required=True, type=int)
    parser.add_argument("--out", required=True)
    parser.add_argument("--keep-zip", action="store_true")
    args = parser.parse_args()
    metadata_path = Path(args.metadata)
    data = json.loads(metadata_path.read_text())
    artifacts = data["artifacts"] if isinstance(data, dict) else data
    matches = [entry for entry in artifacts if entry["id"] == args.artifact_id]
    require(len(matches) == 1, "artifact metadata identity")
    artifact = matches[0]
    match = re.fullmatch(r"ced9-cells-48903108619-1-s(\d+)-b([0-3])", artifact["name"])
    require(match is not None, "only original checkpoint artifacts are accepted")
    shard, block = map(int, match.groups())
    require(0 <= shard < 24 and not artifact["expired"], "shard or expiration")
    require(artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == HEAD, "API run binding")
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]), "API ZIP digest missing")
    url = os.environ["H3_ARTIFACT_DOWNLOAD_URL"]
    require(url.startswith("https://"), "HTTPS file reference required")
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with urllib.request.urlopen(url, timeout=60) as response:
        zipped = response.read(artifact["size_in_bytes"] + 1)
    require(len(zipped) == artifact["size_in_bytes"], "ZIP byte length")
    require("sha256:" + digest(zipped) == artifact["digest"], "ZIP digest differs from GitHub API")
    name = f"block-{block}.tar.gz"
    with zipfile.ZipFile(io.BytesIO(zipped)) as archive:
        members = archive.infolist()
        require(len(members) == 1 and members[0].filename == name, "unexpected ZIP member set")
        require(not members[0].is_dir() and not stat.S_ISLNK(members[0].external_attr >> 16),
                "ZIP member is not a regular checkpoint")
        bundle = archive.read(members[0])
    with tarfile.open(fileobj=io.BytesIO(bundle), mode="r:gz") as archive:
        index = json.load(archive.extractfile("bundle-index.json"))
    binding = index["binding"]
    require(index["session_id"] == "sess-20261211-2240-ced9" and index["stock_verdict"] is None,
            "original session identity")
    require(str(binding["github_run_id"]) == str(RUN)
            and str(binding["github_run_attempt"]) == str(ATTEMPT)
            and binding["github_harness_commit"] == HEAD, "native bundle workflow binding")
    require(binding["source_commit"] == SOURCE and binding["manifest_sha256"] == MANIFEST
            and binding["request_sha256"] == REQUEST and binding["harness_sha256"] == HARNESS
            and binding["mode"] == "full" and binding["shard"] == shard
            and index["block"] == block, "native bundle exact source/request pins")
    expected = list(range(shard, 842, 24))[block * 10:(block + 1) * 10]
    require(index["requested_row_indices"] == expected, "checkpoint row selection")
    out = Path(args.out)
    bundle_path = out / "bundles" / f"s{shard}" / name
    atomic(bundle_path, bundle)
    if args.keep_zip:
        atomic(out / "zips" / (artifact["name"] + ".zip"), zipped)
    receipt = {
        "schema_version": 1,
        "operator_session_id": "sess-20261211-2242-f2f3",
        "original_session_id": "sess-20261211-2240-ced9",
        "transfer_started_utc": started,
        "artifact_id": artifact["id"],
        "artifact_name": artifact["name"],
        "api_artifact_url": artifact["url"],
        "api_metadata_sha256": digest(metadata_path.read_bytes()),
        "zip_bytes": len(zipped),
        "zip_sha256": digest(zipped),
        "zip_digest_matches_github_api": True,
        "zip_retained": args.keep_zip,
        "bundle_path": str(bundle_path.relative_to(out)),
        "bundle_bytes": len(bundle),
        "bundle_sha256": digest(bundle),
        "binding": binding,
        "shard": shard,
        "block": block,
        "requested_row_indices": expected,
        "producer_accepted_row_indices": index["accepted_row_indices"],
        "independent_proof_authentication": "pending unchanged collect.py",
        "stock_verdict": None,
        "whole_H3_proved": False,
    }
    receipt_path = out / "transfers" / (str(artifact["id"]) + ".json")
    if receipt_path.exists():
        prior = json.loads(receipt_path.read_text())
        require(prior["zip_sha256"] == receipt["zip_sha256"]
                and prior["bundle_sha256"] == receipt["bundle_sha256"], "prior transfer changed")
    else:
        atomic(receipt_path, (json.dumps(receipt, indent=2) + "\n").encode())
    print(json.dumps({"artifact_id": artifact["id"], "shard": shard, "block": block,
                      "bundle_bytes": len(bundle), "digest_authenticated": True,
                      "producer_accepted": len(index["accepted_row_indices"]),
                      "independent_proof_authentication": "pending"}))


if __name__ == "__main__":
    main()
