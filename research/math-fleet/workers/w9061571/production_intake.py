"""Prepare the three-file intake and validate it with the current production reader."""

import argparse
from datetime import datetime, timezone
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys


WORKER = Path(__file__).resolve().parent
BASE = WORKER / "intake-base"
REPOSITORY = BASE / "repo.git"


def git(*arguments, data=None):
    return subprocess.run(
        ["git", "-C", str(REPOSITORY), *arguments], input=data, check=True,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180,
    ).stdout


def overlay(tree, updates):
    entries = {}
    for record in git("ls-tree", "-z", tree).split(b"\0"):
        if record:
            attributes, name = record.split(b"\t", 1)
            entries[name.decode()] = attributes.decode()
    directories = {}
    for path, object_id in updates.items():
        name, separator, remainder = path.partition("/")
        if separator:
            directories.setdefault(name, {})[remainder] = object_id
        else:
            entries[name] = "100644 blob " + object_id
    for name, children in directories.items():
        if name in entries:
            attributes = entries[name].split()
            assert attributes[1] == "tree"
            child = attributes[2]
        else:
            child = git("mktree", "--missing", data=b"").decode().strip()
        entries[name] = "040000 tree " + overlay(child, children)
    data = "".join(attributes + "\t" + name + "\0"
                   for name, attributes in entries.items()).encode()
    return git("mktree", "-z", "--missing", data=data).decode().strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt_worker_sha")
    args = parser.parse_args()
    if re.fullmatch(r"[0-9a-f]{40}", args.receipt_worker_sha) is None:
        raise SystemExit("The immutable accepted-receipt worker commit is required")
    base = (BASE / "main.txt").read_text().strip()
    assert re.fullmatch(r"[0-9a-f]{40}", base)
    assert git("show", base + ":tools/oma_publish.py") == (BASE / "oma_publish.py").read_bytes()
    assert git("show", base + ":verification/oma-publication/ready.json") == (BASE / "ready.json").read_bytes()
    subprocess.run(
        [sys.executable, str(WORKER / "prepare_intake.py"), str(BASE / "ready.json"),
         args.receipt_worker_sha, str(WORKER / "intake")],
        check=True, stdout=subprocess.DEVNULL,
    )
    row = json.loads((WORKER / "intake/row.json").read_bytes())
    expected = {
        "verification/oma-publication/ready.json": (WORKER / "intake/ready.json").read_bytes(),
        row["source"]: (WORKER / "certificate" / row["path"]).read_bytes(),
        row["receipt"]: (WORKER / "accepted/fork/verdict.json").read_bytes(),
    }
    objects = {name: git("hash-object", "-w", "--stdin", data=data).decode().strip()
               for name, data in expected.items()}
    assert objects[row["source"]] == row["blob"]
    assert objects[row["receipt"]] == row["receipt_source_blob"]
    tree = overlay(git("rev-parse", base + "^{tree}").decode().strip(), objects)
    spec = importlib.util.spec_from_file_location("a262_current_publisher", BASE / "oma_publish.py")
    publisher = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(publisher)
    candidate = publisher.archive_candidate(
        str(REPOSITORY), tree, "verification/oma-publication", row["path"],
        row["source"], row["sha256"], row["receipt"], row["receipt_sha256"],
    )
    assert candidate["path"] == row["path"]
    assert candidate["digest"] == row["sha256"]
    assert candidate["source"] == expected[row["source"]]
    assert candidate["prerequisite_path"] == row["prerequisite_path"]
    commit = git(
        "-c", "user.name=W9061571 publication",
        "-c", "user.email=w9061571@users.noreply.github.com",
        "commit-tree", tree, "-p", base,
        data=b"Archive verified A262982 R2.H1 proof through one million\n",
    ).decode().strip()
    changes = {}
    for line in git("diff", "--name-status", "--no-renames", base, commit).decode().splitlines():
        status, path = line.split("\t")
        changes[path] = status
    assert changes == {path: "M" if path.endswith("/ready.json") else "A"
                       for path in expected}
    receipt = {
        "verified_utc": datetime.now(timezone.utc).isoformat(),
        "main": base, "worker": args.receipt_worker_sha, "commit": commit,
        "tree": tree, "changes": changes, "blobs": objects,
        "published_reader_source": git("hash-object", str(BASE / "oma_publish.py")).decode().strip(),
        "real_archive_candidate": "passed", "prerequisite": candidate["prerequisite_path"],
    }
    (WORKER / "intake/production-validated.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()
