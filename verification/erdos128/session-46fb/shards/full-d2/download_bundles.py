#!/usr/bin/env python3
"""Download same-run artifact ZIPs and require their original GitHub digests.

Authentication is used only for the GitHub API request.  A signed storage
redirect is fetched without forwarding the GitHub token.  ZIP members are
extracted individually with explicit size, path and file-type checks.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import empty_directory, github_identity, read_json, require, safe_path
from common import utc, write_json


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def response_for(url, token):
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    try:
        return urllib.request.build_opener(NoRedirect).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "GitHub artifact request failed")
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlparse(location)
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password,
                "Invalid signed artifact redirect")
        # Deliberately create a fresh request with no Authorization header.
        return urllib.request.urlopen(urllib.request.Request(location), timeout=60)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True)
    parser.add_argument("--destination", required=True)
    parser.add_argument("--report", required=True)
    args = parser.parse_args()
    index = read_json(args.index)
    identity = github_identity()
    require(index["identity"] == identity and index["repository"] == "tharunekam/math-work", "Index identity mismatch")
    expected = {p + "-" + s for p in ("receipt", "objects") for s in tuple(f"s{i:02d}" for i in range(24))}
    require(set(index["artifacts"]) == expected, "Wrong artifact index coverage")
    root = empty_directory(args.destination)
    reports = []
    for key, artifact in sorted(index["artifacts"].items()):
        require(0 < artifact["size_in_bytes"] < 100_000_000, "Oversized artifact")
        require(artifact["name"] == "e12846fulld2-" + key + "-" + identity["run_id"] + "-" + identity["run_attempt"],
                "Artifact name/run binding mismatch")
        url = "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/" + str(int(artifact["id"])) + "/zip"
        archive = root / (key + ".zip")
        digest, size = hashlib.sha256(), 0
        with response_for(url, os.environ["GH_TOKEN"]) as response, archive.open("xb") as out:
            for block in iter(lambda: response.read(1024 * 1024), b""):
                size += len(block)
                require(size < 100_000_000, "Artifact response exceeded the download budget")
                digest.update(block)
                out.write(block)
        actual = digest.hexdigest()
        require("sha256:" + actual == artifact["digest"], "Original ZIP digest differs from GitHub metadata")
        require(size == artifact["size_in_bytes"], "Original ZIP size differs from GitHub metadata")
        target = root / key
        target.mkdir()
        members, total, seen = [], 0, set()
        with zipfile.ZipFile(archive) as zf:
            require(len(zf.infolist()) <= 20000, "ZIP member count exceeds bounded workflow budget")
            for member in zf.infolist():
                path = safe_path(member.filename.rstrip("/") if member.is_dir() else member.filename)
                require(path.as_posix() not in seen, "Duplicate ZIP member")
                seen.add(path.as_posix())
                require(not member.flag_bits & 1, "Encrypted ZIP member")
                kind = stat.S_IFMT(member.external_attr >> 16)
                require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "Symlink or special ZIP member")
                dest = target.joinpath(*path.parts)
                if member.is_dir():
                    require(kind in (0, stat.S_IFDIR), "ZIP directory type mismatch")
                    dest.mkdir(parents=True, exist_ok=True)
                    continue
                require(kind in (0, stat.S_IFREG), "ZIP file type mismatch")
                total += member.file_size
                require(0 <= member.file_size <= 256_000_000 and total <= 512_000_000,
                        "Expanded artifact exceeds the bounded per-artifact budget")
                dest.parent.mkdir(parents=True, exist_ok=True)
                h, count = hashlib.sha256(), 0
                with zf.open(member) as source, dest.open("xb") as out:
                    for block in iter(lambda: source.read(1024 * 1024), b""):
                        count += len(block)
                        require(count <= member.file_size, "Expanded ZIP member exceeds declared size")
                        h.update(block)
                        out.write(block)
                require(count == member.file_size, "Truncated ZIP member")
                members.append({"path": path.as_posix(), "bytes": count, "sha256": h.hexdigest()})
        reports.append({"artifact_id": artifact["id"], "artifact_name": artifact["name"],
                        "zip_bytes": size, "zip_sha256": actual, "members": members,
                        "original_zip_digest_matched": True})
        # The exact original remains the named, immutable GitHub artifact.
        archive.unlink()
    write_json(args.report, {"identity": identity, "ended_at_utc": utc(), "artifacts": reports,
                             "original_zip_digests_matched": True, "whole_domain_binding": False})
    print(json.dumps({"downloaded_artifacts": len(reports), "all_original_digests_matched": True}))


if __name__ == "__main__":
    main()

