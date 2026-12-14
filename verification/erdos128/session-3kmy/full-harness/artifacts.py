#!/usr/bin/env python3
"""Fetch only the sixteen receipt/object pairs from the current run and attempt."""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import sys
import urllib.request
import zipfile
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, utc, write_json
from reuse_common import download_artifact
from run import github_identity
from validate import REPOSITORY, WORKFLOW, WORKERS, require


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    root = Path(args.output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    identity = github_identity(os.environ)
    base = "https://api.github.com/repos/" + REPOSITORY
    token = os.environ["GH_TOKEN"]
    def get(path):
        request = urllib.request.Request(base + path, headers={"Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.urlopen(request, timeout=60) as response:
            return json.loads(response.read())
    run = get("/actions/runs/" + identity["run_id"])
    require(str(run["run_attempt"]) == identity["run_attempt"] and run["head_sha"] == identity["control_commit"]
            and run["path"].split("@")[0] == WORKFLOW, "Current GitHub run/attempt/workflow mismatch")
    response = get("/actions/runs/" + identity["run_id"] + "/artifacts?per_page=100&page=1")
    require(response["total_count"] <= 2000, "Unexpected artifact pagination budget")
    all_artifacts = list(response["artifacts"])
    for page in range(2, (response["total_count"] + 99) // 100 + 1):
        more = get("/actions/runs/" + identity["run_id"] + "/artifacts?per_page=100&page=" + str(page))
        require(more["total_count"] == response["total_count"], "Artifact inventory changed during pagination")
        all_artifacts.extend(more["artifacts"])
    require(len(all_artifacts) == response["total_count"], "Incomplete artifact inventory")
    expected = {"e1283kmy-full-" + part + "-" + role + "-" + identity["run_id"] + "-" + identity["run_attempt"]:
                part + "-" + role for role in WORKERS for part in ("receipt", "objects")}
    selected = {}
    for artifact in all_artifacts:
        if artifact["name"] not in expected:
            continue
        key = expected[artifact["name"]]
        require(key not in selected and not artifact["expired"], "Duplicate or expired same-run artifact")
        require(0 < artifact["size_in_bytes"] < 300_000_000
                and re.fullmatch(r"sha256:[a-f0-9]{64}", artifact.get("digest", "")),
                "Missing digest or oversized artifact")
        require(str(artifact["workflow_run"]["id"]) == identity["run_id"]
                and artifact["workflow_run"]["head_sha"] == identity["control_commit"], "Cross-run artifact")
        selected[key] = artifact
    require(set(selected) == set(expected.values()), "All sixteen current receipt/object pairs are required")
    write_json(root / "index.json", {"identity": identity, "repository": REPOSITORY,
                                    "observed_at_utc": utc(), "run": run, "artifacts": selected})
    reports = []
    for key, artifact in sorted(selected.items()):
        spec = {"artifact_id": artifact["id"], "name": artifact["name"], "bytes": artifact["size_in_bytes"],
                "sha256": artifact["digest"].removeprefix("sha256:")}
        archive, transport = download_artifact(spec, REPOSITORY, root / "archives", os.environ)
        part = key.split("-", 1)[0]
        expected_members = {"manifest.json", "evidence.tar.gz" if part == "receipt" else "objects.tar.gz"}
        destination = root / key
        destination.mkdir()
        members = {}
        with zipfile.ZipFile(archive) as source:
            require(len(source.namelist()) == 2 and set(source.namelist()) == expected_members,
                    "Exact same-run artifact ZIP members")
            for info in source.infolist():
                kind = stat.S_IFMT(info.external_attr >> 16)
                require(kind in (0, stat.S_IFREG) and not (info.flag_bits & 1)
                        and 0 <= info.file_size <= 300_000_000, "Invalid ZIP member type or size")
                target = destination / info.filename
                count = 0
                with source.open(info) as incoming, target.open("xb") as out:
                    for chunk in iter(lambda: incoming.read(1024 * 1024), b""):
                        count += len(chunk)
                        require(count <= info.file_size, "Expanded ZIP member exceeds its bound")
                        out.write(chunk)
                require(count == info.file_size, "Truncated ZIP member")
                members[info.filename] = binding(target)
        reports.append({"key": key, "artifact_id": artifact["id"], "transport": transport, "members": members})
        # The immutable GitHub ZIP identity is retained in index/report; archive payload need not be duplicated.
        archive.unlink()
    write_json(root / "download-report.json", {"identity": identity, "artifacts": reports,
                                               "all_original_zip_digests_matched": True, "ended_at_utc": utc()})
    print(json.dumps({"downloaded_same_run_artifacts": len(reports), "all_zip_digests_matched": True}))


if __name__ == "__main__":
    main()
