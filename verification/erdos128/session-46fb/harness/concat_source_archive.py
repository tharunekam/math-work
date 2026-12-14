#!/usr/bin/env python3
"""Reassemble one immutable full-D2 source archive from two committed chunks.

This transports existing source bytes only. It never changes the proof source,
manifest, plan, request or active selector, and confers no Lean acceptance.
Publication uses the existing session's ordinary pull/rebase/push publisher.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
PREFIX = "verification/erdos128/session-46fb"
SOURCE = PREFIX + "/shards/full-d2/source"
REPOSITORY = "tharunekam/math-work"
SESSION = "sess-20261214-0605-46fb"
CHUNK_SOURCE_COMMIT = "2b1fa3ebed12d9c4962a21cf89d2b70be5c9c50b"
ARCHIVE = {
    "path": SOURCE + "/full-d2-source.tar.gz",
    "bytes": 14091889,
    "sha256": "17f9171dd2bddccfb12dc7cd6ad219ac5a55dea2d1e171a0344a4c93a8c1238c",
    "git_blob": "0e7a438a4d1c127e6922d39426a65d34c72033de",
}
CHUNKS = [
    {"path": SOURCE + "/transport/part00", "bytes": 7200000,
     "sha256": "295b4234a1cea2ad98df97e81ed8b6880b587f6ae2c15006eef9b6cde879739a",
     "git_blob": "942fa148b97778eb47e2fa23778164afa437f7bd"},
    {"path": SOURCE + "/transport/part01", "bytes": 6891889,
     "sha256": "23feb0d1228f37fe5220ac90384a8f374f721fb6da6f92dfc6129db7edac3f8b",
     "git_blob": "c62b86a2a8a2d9d74faabdbb2c139405232ec895"},
]


def require(value, message):
    if not value:
        raise ValueError(message)


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def authenticate(raw, expected):
    require(binding(raw) == {key: expected[key] for key in ("bytes", "sha256", "git_blob")},
            "Immutable source byte binding mismatch: " + expected.get("path", "archive"))


def join_chunks(chunks):
    require(type(chunks) is list and len(chunks) == len(CHUNKS) == 2, "Exactly two source chunks required")
    for raw, expected in zip(chunks, CHUNKS):
        authenticate(raw, expected)
    joined = b"".join(chunks)
    authenticate(joined, ARCHIVE)
    return joined


def safe_output(repo, relative):
    require(relative.startswith(SOURCE + "/") and "\\" not in relative and ":" not in relative,
            "Output outside owned source transport")
    require(all(part not in ("", ".", "..") for part in relative.split("/")), "Noncanonical output path")
    current = repo
    for part in relative.split("/"):
        current = current / part
        require(not current.is_symlink(), "Output traverses a symbolic link")
    require(current.resolve().is_relative_to(repo), "Output escapes checkout")
    return current


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path)
    parser.add_argument("--check-archive", type=Path,
                        help="Read-only local exact chunk/final-byte check; never publishes")
    args = parser.parse_args()
    if args.check_archive is not None:
        require(args.repository is None, "Local byte check cannot also publish")
        raw = args.check_archive.read_bytes()
        joined = join_chunks([raw[:CHUNKS[0]["bytes"]], raw[CHUNKS[0]["bytes"]:]])
        print(json.dumps({"status": "EXACT_CHUNK_ROUNDTRIP_PASSED", "archive": binding(joined),
                          "chunks": CHUNKS, "Lean_acceptance": False}, sort_keys=True))
        return
    require(args.repository is not None, "Repository required for hosted transport")
    repo = args.repository.resolve()
    harness = repo / PREFIX / "harness"
    sys.path.insert(0, str(harness))
    from remote_publish import git, publish, BRANCH
    require(os.environ.get("GITHUB_ACTIONS") == "true" and
            os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Owned GitHub Actions transport only")
    control = os.environ.get("GITHUB_SHA", "")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(re.fullmatch(r"[0-9a-f]{40}", control) and re.fullmatch(r"[1-9][0-9]{0,19}", run_id) and
            re.fullmatch(r"[1-9][0-9]{0,5}", attempt), "Invalid workflow identity")
    require(git(repo, "rev-parse", "HEAD").stdout.decode().strip() == control, "Immutable control checkout differs")
    require(not git(repo, "status", "--porcelain", "--untracked-files=no").stdout,
            "Control checkout contains tracked edits")
    inputs = []
    for path in (Path(__file__).resolve(), harness / "remote_publish.py", harness / "active.json"):
        require(path.is_relative_to(repo), "Driver is outside the immutable control checkout")
        relative = path.relative_to(repo).as_posix()
        raw = git(repo, "show", control + ":" + relative).stdout
        require(path.read_bytes() == raw, "Control driver/selector bytes differ from committed bytes")
        inputs.append({"path": relative, **binding(raw)})
    active = json.loads((harness / "active.json").read_bytes())
    require(active.get("action") == "concat_source_archive", "This job requires its exact transport action")
    spec = active["concat_source_archive"]
    require(set(spec) == {"source_commit"}, "Only one immutable chunk source commit may be selected")
    source = spec["source_commit"]
    require(source == CHUNK_SOURCE_COMMIT, "Exact reviewed immutable chunk source required")
    git(repo, "fetch", "--filter=blob:none", "--depth=1", "--no-tags", "origin", source)
    require(git(repo, "rev-parse", source + "^{commit}").stdout.decode().strip() == source,
            "Source does not identify the required commit")
    chunks = []
    for expected in CHUNKS:
        listing = git(repo, "ls-tree", "-z", source, "--", expected["path"]).stdout
        wanted = ("100644 blob " + expected["git_blob"] + "\t" + expected["path"]).encode() + b"\0"
        require(listing == wanted, "Source tree does not contain the exact ordinary chunk blob")
        size = git(repo, "cat-file", "-s", expected["git_blob"]).stdout.decode().strip()
        require(size == str(expected["bytes"]), "Chunk size differs before loading")
        raw = git(repo, "cat-file", "blob", expected["git_blob"]).stdout
        authenticate(raw, expected)
        chunks.append(raw)
    archive = join_chunks(chunks)
    receipt_path = SOURCE + "/transport/concatenation-" + run_id + "-" + attempt + ".json"
    output = safe_output(repo, ARCHIVE["path"])
    receipt = safe_output(repo, receipt_path)
    require(not receipt.exists(), "Refuse to overwrite an existing transport receipt")
    if output.exists():
        require(output.is_file(), "Archive output is not an ordinary file")
        authenticate(output.read_bytes(), ARCHIVE)
    git(repo, "fetch", "--no-tags", "origin", "refs/heads/" + BRANCH)
    remote = git(repo, "rev-parse", "FETCH_HEAD").stdout.decode().strip()
    for path, expected in ((ARCHIVE["path"], ARCHIVE), (receipt_path, None)):
        listing = git(repo, "ls-tree", "-z", remote, "--", path).stdout
        if listing:
            require(expected is not None and listing ==
                    ("100644 blob " + expected["git_blob"] + "\t" + path).encode() + b"\0",
                    "Remote output already exists with different bytes or is a receipt")
    output.parent.mkdir(parents=True, exist_ok=True)
    if not output.exists():
        with output.open("xb") as stream:
            stream.write(archive)
    authenticate(output.read_bytes(), ARCHIVE)
    receipt.parent.mkdir(parents=True, exist_ok=True)
    record = {"schema_version": 1, "kind": "E128_D2_FULL_SOURCE_ARCHIVE_CONCATENATION",
              "status": "EXACT_ORIGINAL_ARCHIVE_REASSEMBLED", "session_id": SESSION,
              "created_utc": datetime.now(timezone.utc).isoformat(), "source_commit": source,
              "control_commit": control, "run_id": run_id, "run_attempt": attempt,
              "chunks": CHUNKS, "archive": ARCHIVE, "control_inputs": inputs,
              "chunk_files_preserved": True, "Lean_acceptance": False,
              "full_D2_donor_proved": False, "registered_stock_verdict": None}
    with receipt.open("x", encoding="utf8") as stream:
        stream.write(json.dumps(record, sort_keys=True, indent=2) + "\n")
    git(repo, "config", "user.name", "tharunekam")
    git(repo, "config", "user.email", "tharunekam@users.noreply.github.com")
    git(repo, "checkout", "-b", "full-d2-source-" + run_id + "-" + attempt)
    publish(repo, [ARCHIVE["path"], receipt_path], "checkpoint: authenticate exact full D2 source archive transport")
    print(json.dumps({"status": "SOURCE_ARCHIVE_TRANSPORT_PUBLISHED", "archive": ARCHIVE,
                      "receipt": receipt_path, "Lean_acceptance": False}, sort_keys=True))


if __name__ == "__main__":
    main()
