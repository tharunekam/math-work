"""Verify the W116 owner's exact bundle and advertised fork ref before enrolling its refreshed packet."""
import argparse
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile
import zipfile

FORK = "https://github.com/tharunekam/open-math-agents.git"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
FORK_REF = "refs/heads/batch/w116-erdos107-two-positive-signs-catalog-f1ea29bd"
BUNDLE_REF = "refs/heads/w116-checked-catalog"
BASE = "f1ea29bd9d08a01ecd6185dd716a04d2b9cc218a"
HEAD = "259ad9fd3cd641f7cd8d1708b015948ef563b97a"
TREE = "f4b52e9480216c758f3440c54d2db8bb5a6ccd78"
ARCHIVE = "60e4736d6afb6374c63881f25768bd9cdbc94a76c2c274f9f6668f5db1281f02"
RECEIPT_BLOB = "b04944f3ec9ae29b6b5f8d09f2a7b5263f90065c"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def oid(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *map(str, args)])


def check(archive, receipt_path, receiver_path):
    raw = receipt_path.read_bytes()
    require(oid(raw) == RECEIPT_BLOB, "The five-file receipt differs from the checked owner packet")
    receipt = json.loads(raw)
    require((receipt["fork_head"], receipt["sole_parent_and_checker_commit"], receipt["fork_tree"],
             "refs/heads/" + receipt["fork_branch"]) == (HEAD, BASE, TREE, FORK_REF),
            "Invalid receipt bindings")
    require(archive.stat().st_size == 434034 and sha256(archive.read_bytes()).hexdigest() == ARCHIVE,
            "The GitHub ZIP differs from artifact 15949707196 of the owner's second stock run")
    with tempfile.TemporaryDirectory() as d, zipfile.ZipFile(archive) as z:
        work = Path(d)
        def member(name):
            matches = [s for s in z.namelist() if PurePosixPath(s).name == name]
            require(len(matches) == 1, f"Missing or ambiguous archive member: {name}")
            return z.read(matches[0])
        bundle = member("five-files.bundle")
        digest = sha256(bundle).hexdigest()
        require(member("bundle.sha256").split() == [digest.encode(), b"five-files.bundle"],
                "The archived bundle checksum does not match the bundle")
        require(member("current-commit.txt").decode().strip() == HEAD and
                member("current-tree.txt").decode().strip() == TREE, "Wrong archive head or tree")
        stock = json.loads(member("receipt.json"))
        primary = next(r for r in receipt["files"] if r["label"] == "reduction")
        require(stock == primary["independent_confirmation"]["stock_receipt"], "Wrong archived stock receipt")
        header, divider, pack = bundle.partition(b"\n\n")
        require(divider and pack.startswith(b"PACK"), "Invalid bundle header")
        prerequisites = [s[1:].split(b" ", 1)[0].decode() for s in header.splitlines() if s.startswith(b"-")]
        require(prerequisites == [BASE], "The bundle must require just the checked parent")
        path = work / "owner.bundle"
        path.write_bytes(bundle)
        receiver = receiver_path if receiver_path is not None else work / "receiver.git"
        require(not receiver.exists() or (receiver.is_dir() and not any(receiver.iterdir())),
                "The receiver path must be new or empty")
        git("init", "--bare", "--quiet", receiver)
        def cmd(*argv):
            return git("-C", receiver, *argv)
        cmd("remote", "add", "upstream", UPSTREAM)
        cmd("config", "remote.upstream.promisor", "true")
        cmd("config", "remote.upstream.partialclonefilter", "blob:none")
        cmd("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
            "upstream", f"{BASE}:refs/heads/checked-base")
        cmd("bundle", "verify", path)
        require(cmd("bundle", "list-heads", path).splitlines() == [(HEAD + " " + BUNDLE_REF).encode()],
                "The bundle advertises a different commit or ref")
        cmd("fetch", "--quiet", "--no-tags", path, BUNDLE_REF + ":refs/heads/replayed")
        require(cmd("rev-parse", "replayed").decode().strip() == HEAD and
                cmd("show", "-s", "--format=%P", "replayed").decode().strip() == BASE and
                cmd("rev-parse", "replayed^{tree}").decode().strip() == TREE, "Native Git replay disagrees")
        expected = {row["raw_verdict"]["file"]: row for row in receipt["files"]}
        diff = cmd("diff", "--no-renames", "--name-status", BASE, HEAD).decode()
        require(diff == "".join("A\t" + path + "\n" for path in sorted(expected)) and len(expected) == 5,
                "The owner bundle must add exactly the single reduction and four original proofs")
        for name, row in expected.items():
            entry = cmd("ls-tree", HEAD, "--", name).decode().rstrip("\n")
            require(entry == "100644 blob " + row["source_git_blob"] + "\t" + name, "Wrong file mode or blob: " + name)
            data = cmd("cat-file", "blob", row["source_git_blob"])
            require(len(data) == row["source_bytes"] and sha256(data).hexdigest() == row["source_sha256"],
                    "Source differs from original stock verification: " + name)
    fork_oid = None
    try:
        observation = subprocess.run(["git", "ls-remote", "--refs", FORK, FORK_REF],
                                     capture_output=True, text=True, check=False, timeout=90)
        fork_rc, lines = observation.returncode, observation.stdout.splitlines()
    except (OSError, subprocess.TimeoutExpired):
        fork_rc, lines = None, []
    if fork_rc != 0:
        state = "unavailable"
    elif not lines:
        state = "absent"
    elif len(lines) == 1 and len(lines[0].split("\t")) == 2 and lines[0].split("\t")[1] == FORK_REF:
        fork_oid = lines[0].split("\t")[0]
        state = "advertised" if fork_oid == HEAD else "different"
    else:
        state = "unavailable"
    return {"readback_utc": datetime.now(timezone.utc).isoformat(), "transport_verified": True,
            "fork": FORK, "fork_ref": FORK_REF, "fork_state": state, "fork_observed_oid": fork_oid,
            "fork_advertises_checked_head": state == "advertised", "fork_probe_exit": fork_rc,
            "head": HEAD, "sole_parent": BASE, "tree": TREE, "file_count": 5, "artifact_id": 15949707196,
            "archive_sha256": ARCHIVE, "artifact_bundle_sha256": digest, "bundle_ref": BUNDLE_REF,
            "receipt_blob": RECEIPT_BLOB, "live_signed_priority_checked": False,
            "enrollment_performed": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="the unmodified ZIP downloaded from artifact 15949707196")
    parser.add_argument("receipt", type=Path, help="the prepared owner stock-receipt.json")
    parser.add_argument("--receiver", type=Path, help="preserve the native bare receiver in this new or empty directory")
    parser.add_argument("--output", type=Path, help="write the JSON receipt here in addition to standard output")
    parser.add_argument("--require-advertised", action="store_true",
                        help="exit 2 after reporting if the fork does not advertise the checked commit")
    args = parser.parse_args()
    checked = check(args.archive, args.receipt, args.receiver)
    serialized = json.dumps(checked, sort_keys=True, indent=2) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(serialized)
    print(serialized, end="")
    if args.require_advertised and not checked["fork_advertises_checked_head"]:
        sys.exit(2)
