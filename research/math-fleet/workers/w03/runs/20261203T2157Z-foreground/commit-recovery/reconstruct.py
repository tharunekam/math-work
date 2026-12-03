"""Reconstruct these two public, unsigned GitData commit objects offline."""

from datetime import datetime
from hashlib import sha1
import json
from pathlib import Path
import subprocess


def commit_payload(metadata, author_offset, committer_offset, trailing_bytes=b""):
    lines = ["tree " + metadata["tree"]["sha"]]
    lines.extend("parent " + parent["sha"] for parent in metadata["parents"])
    for role, offset in (("author", author_offset), ("committer", committer_offset)):
        identity = metadata[role]
        epoch = int(datetime.fromisoformat(identity["date"].replace("Z", "+00:00")).timestamp())
        lines.append(f"{role} {identity['name']} <{identity['email']}> {epoch} {offset}")
    return ("\n".join(lines) + "\n\n" + metadata["message"]).encode("utf-8") + trailing_bytes


def commit_id(payload):
    return sha1(b"commit " + str(len(payload)).encode("ascii") + b"\0" + payload).hexdigest()


def check_known_records():
    inputs = Path(__file__).with_name("known-git-data.json")
    records = []
    for metadata in json.loads(inputs.read_bytes()):
        payload = commit_payload(metadata, "-0600", "-0600")
        python_oid = commit_id(payload)
        git_oid = subprocess.check_output(
            ["git", "hash-object", "-t", "commit", "--stdin"], input=payload
        ).decode().strip()
        assert python_oid == git_oid == metadata["sha"]
        records.append({
            "known_sha": metadata["sha"], "github_url": metadata["html_url"],
            "author_utc": metadata["author"]["date"], "payload_bytes": len(payload),
            "recomputed_python_sha": python_oid, "recomputed_git_sha": git_oid,
            "wrong_utc_offset_sha": commit_id(commit_payload(metadata, "+0000", "+0000")),
            "wrong_trailing_lf_sha": commit_id(payload + b"\n"),
        })
    return records


if __name__ == "__main__":
    print(json.dumps(check_known_records(), indent=2))
