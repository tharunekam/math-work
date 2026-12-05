#!/usr/bin/env python3
"""Recheck all empty changed-file observations against immutable native Git trees.

Usage: python3 verify_empty_paths.py AUDITOR_CHECKOUT RAW_CENSUS NEW_OUTPUT \
    --repo COMMIT_GRAPH.git [--fetch] [--minutes 30]

The auditor checkout must be math-work at 2e2b268c. The optional fetch reads
only commit objects from the official upstream. With missing objects, a shallow
history, multiple merge bases, a timeout, or unequal trees the claimed empty
version is put in the unresolved output. It never becomes a verified empty list.
Inputs and existing output directories are never modified.
"""
import argparse
from contextlib import contextmanager
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

AUDITOR = "2e2b268cd66510936e654b2d7e81a4f3a8140c61"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
OID = re.compile(r"[a-f0-9]{40}")
INPUTS = ("current-roster.jsonl.gz", "current-paths.jsonl.gz", "unresolved.jsonl.gz")


def checked_oid(value):
    if not isinstance(value, str) or not OID.fullmatch(value):
        raise ValueError("invalid Git object ID")
    return value


def version(number, base, head):
    if type(number) is not int or number <= 0:
        raise ValueError("invalid pull request number")
    return number, checked_oid(base), checked_oid(head)


def row_version(row):
    return version(row["pr"], row["base"], row["head"])


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def rows(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


@contextmanager
def gz_writer(path):
    with path.open("xb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as binary:
        with io.TextIOWrapper(binary, encoding="utf-8", newline="\n") as stream:
            yield stream


def write_row(stream, row):
    stream.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def git(repo, *args, stdin=None, timeout=90):
    return subprocess.run(["git", "-C", str(repo), *args], input=stdin, capture_output=True,
                          check=True, timeout=timeout).stdout


def load_auditor(repo):
    if git(repo, "rev-parse", "HEAD").decode().strip() != AUDITOR:
        raise ValueError("wrong math-work auditor checkout")
    path = repo / "research/math-fleet/workers/w68/open-batch-index/audit.py"
    pinned = git(repo, "show", AUDITOR + ":" + str(path.relative_to(repo)))
    if path.read_bytes() != pinned:
        raise ValueError("modified auditor implementation")
    publisher = repo / "tools/oma_publish.py"
    if publisher.read_bytes() != git(repo, "show", AUDITOR + ":tools/oma_publish.py"):
        raise ValueError("modified publisher dependency")
    spec = importlib.util.spec_from_file_location("verified_w68_audit", path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def commit_tree(repo, oid):
    """Read the root from the hash-bound commit header; tree contents are unneeded."""
    raw = git(repo, "cat-file", "commit", checked_oid(oid), timeout=30)
    git_object = b"commit " + str(len(raw)).encode("ascii") + b"\0" + raw
    if hashlib.sha1(git_object).hexdigest() != oid:
        raise ValueError("commit bytes disagree with the pinned Git object ID")
    first = raw.split(b"\n", 1)[0]
    if not first.startswith(b"tree "):
        raise ValueError("missing root tree")
    return checked_oid(first[5:].decode("ascii"))


def inspect_empty(audit, repo, pr):
    number, base, head = pr
    result = {"pr": number, "base": base, "head": head}
    try:
        # This existing audited routine rejects shallow ancestry, walks the
        # closed DAG, and insists on a unique best common ancestor. It also
        # returns the number of head commits not reachable from base.
        common, ahead = audit.full_merge_pair(repo, base, head)
        common_tree = commit_tree(repo, common)
        head_tree = commit_tree(repo, head)
        result.update(merge_base=common, ahead=ahead, merge_base_tree=common_tree,
                      head_tree=head_tree,
                      disposition="verified_empty" if common_tree == head_tree else "different_trees")
    except (ValueError, OSError, UnicodeError, subprocess.SubprocessError) as error:
        result.update(disposition="unavailable", reason=str(error)[:240])
    return result


def hydrate(repo, group, seconds):
    # Explicit immutable wants. No branch, working tree, or published ref is changed.
    wants = sorted({oid for _, base, head in group for oid in (base, head)})
    git(repo, "-c", "protocol.version=2", "-c", "remote.empty-audit.url=" + UPSTREAM,
        "-c", "remote.empty-audit.promisor=true", "-c", "remote.empty-audit.partialCloneFilter=tree:0",
        "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-prune",
        "--recurse-submodules=no", "--filter=tree:0", "--refmap=", "--stdin", "empty-audit",
        stdin=("".join(oid + "\n" for oid in wants)).encode("ascii"), timeout=seconds)


def run(args):
    src, dst = args.source, args.output
    if dst.exists():
        raise ValueError("output path already exists")
    if args.minutes <= 0:
        raise ValueError("minutes must be positive")
    # Do not allow local replacement commits, grafts, or accidental network
    # hydration to change the graph used for a certificate.
    os.environ.update(GIT_NO_REPLACE_OBJECTS="1", GIT_GRAFT_FILE=os.devnull, GIT_NO_LAZY_FETCH="1")
    audit = load_auditor(args.auditor_checkout)
    summary = json.loads((src / "summary.json").read_text())
    for name in INPUTS:
        if digest(src / name) != summary["sha256"][name]:
            raise ValueError("input checksum mismatch: " + name)
    roster = {}
    for row in rows(src / INPUTS[0]):
        item = version(row["number"], row["baseRefOid"], row["headRefOid"])
        if item[0] in roster:
            raise ValueError("duplicate PR in source roster")
        roster[item[0]] = item
    if len(roster) != summary["listed"]:
        raise ValueError("incomplete source roster")

    dst.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dst.parent) as tmp:
        staging = Path(tmp) / "result"
        staging.mkdir()
        matched = set()
        zero = {}
        counts = {"nonempty": 0, "raw_unresolved": 0, "verified_empty": 0,
                  "different_trees": 0, "unavailable": 0}

        def bind(row):
            key = row_version(row)
            if roster.get(key[0]) != key or key[0] in matched:
                raise ValueError("duplicate, missing, or mismatched input identity")
            matched.add(key[0])
            return key

        with (gz_writer(staging / "verified-paths.jsonl.gz") as passed,
              gz_writer(staging / "unresolved.jsonl.gz") as failed,
              gz_writer(staging / "zero-tree-certificates.jsonl.gz") as certs):
            for row in rows(src / INPUTS[2]):
                bind(row)
                write_row(failed, row)
                counts["raw_unresolved"] += 1
            for row in rows(src / INPUTS[1]):
                key = bind(row)
                files = row["paths"]
                if not isinstance(files, list) or not all(isinstance(p, str) and p for p in files):
                    raise ValueError("malformed input changed-path list")
                if files:
                    write_row(passed, row)
                    counts["nonempty"] += 1
                else:
                    zero[key] = row
            if matched != roster.keys() or counts["raw_unresolved"] != summary["unresolved"]:
                raise ValueError("source partition does not cover the roster")
            if counts["nonempty"] + len(zero) != summary["verified"]:
                raise ValueError("source verified count mismatch")

            repo = args.repo
            if repo is None:
                repo = Path(tmp) / "commits.git"
                subprocess.run(["git", "init", "-q", "--bare", str(repo)], check=True)
            deadline = time.monotonic() + args.minutes * 60
            versions = sorted(zero)
            for start in range(0, len(versions), 24):
                group = versions[start:start+24]
                if args.fetch and time.monotonic() < deadline:
                    try:
                        hydrate(repo, group, max(1, min(210, int(deadline - time.monotonic()))))
                    except (ValueError, OSError, subprocess.SubprocessError):
                        # Some or all objects may already be available locally.
                        pass
                for key in group:
                    if time.monotonic() >= deadline:
                        evidence = {"pr": key[0], "base": key[1], "head": key[2],
                                    "disposition": "unavailable", "reason": "time budget spent"}
                    else:
                        evidence = inspect_empty(audit, repo, key)
                    outcome = evidence["disposition"]
                    counts[outcome] += 1
                    write_row(certs, evidence)
                    if outcome == "verified_empty":
                        write_row(passed, zero[key])
                    else:
                        write_row(failed, dict(evidence, reason=evidence.get("reason",
                                  "claimed empty list has different three-dot root trees")))
        if sum(counts.values()) != len(roster):
            raise ValueError("output partition mismatch")
        verified = counts["nonempty"] + counts["verified_empty"]
        report = {"source_summary_sha256": digest(src / "summary.json"), "source_run": summary["run"],
                  "source_sha256": {n: summary["sha256"][n] for n in INPUTS},
                  "membership_scan_finished": summary["membership_scan_finished"],
                  "auditor_revision": AUDITOR, "counts": counts, "listed": len(roster),
                  "verified": verified, "unresolved": len(roster) - verified,
                  "complete_for_listed_versions": bool(summary["membership_scan_finished"] and verified == len(roster)),
                  "sha256": {p.name: digest(p) for p in sorted(staging.glob("*.gz"))}}
        (staging / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if dst.exists():
            raise ValueError("output path appeared during verification")
        staging.rename(dst)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("auditor_checkout", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--repo", type=Path, help="existing local full-ancestry Git object database")
    parser.add_argument("--fetch", action="store_true", help="read missing commit histories from the official upstream")
    parser.add_argument("--minutes", type=float, default=30)
    print(json.dumps(run(parser.parse_args()), sort_keys=True))


if __name__ == "__main__":
    main()
