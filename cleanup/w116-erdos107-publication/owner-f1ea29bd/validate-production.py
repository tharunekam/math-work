"""Replay the deployed verified-fork reader against the real checked Git objects using a local test approval."""
import argparse
from hashlib import sha1
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

PUBLISHER_BLOB = "633e7521ecf0ee13716a34a1adc7514afb6b119a"
READY_BLOB = "687dc06358df0cc4a66f4a9c63c3f2cace654b54"
EVIDENCE = "b491bd4d1dd22095ef52e4a96b8862dfb2d4ea68"
READY_PATH = "cleanup/w116-erdos107-publication/owner-f1ea29bd/READY_FOR_PUBLISH.json"
TASK = "cleanup:publish-w116-erdos107-five-file-batch"


def git(repo, *argv, data=None, env=None):
    return subprocess.check_output(["git", "-C", str(repo), *map(str, argv)], input=data, env=env)


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def native_replay(math_repo, oma_repo, packet_file, publisher_file=None):
    packet = packet_file.read_bytes()
    if blob(packet) != READY_BLOB:
        raise ValueError("READY candidate differs from the reviewed byte sequence")
    ready = json.loads(packet)
    if git(oma_repo, "rev-parse", ready["fork_head"] + "^{commit}").decode().strip() != ready["fork_head"]:
        raise ValueError("Replay the genuine owner bundle before validating the publisher schema")
    git(math_repo, "cat-file", "-e", EVIDENCE + "^{commit}")
    publisher = publisher_file.read_bytes() if publisher_file is not None else git(math_repo, "cat-file", "blob", PUBLISHER_BLOB)
    if blob(publisher) != PUBLISHER_BLOB:
        raise ValueError("Deployed publisher source differs")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        code = tmp / "oma_publish.py"
        code.write_bytes(publisher)
        prod = runpy.run_path(str(code))
        fixture = tmp / "math-work.git"
        subprocess.run(["git", "init", "--quiet", "--bare", str(fixture)], check=True)
        objects = git(math_repo, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
        (fixture / "objects/info/alternates").write_text(objects + "\n")
        env = os.environ.copy()
        env.update(GIT_AUTHOR_NAME="Local schema fixture", GIT_COMMITTER_NAME="Local schema fixture",
                   GIT_AUTHOR_EMAIL="local-fixture@example.invalid", GIT_COMMITTER_EMAIL="local-fixture@example.invalid")
        def fixture_commit(path, data):
            git(fixture, "read-tree", "--empty")
            oid = git(fixture, "hash-object", "-w", "--stdin", data=data).decode().strip()
            git(fixture, "update-index", "--add", "--cacheinfo", "100644," + oid + "," + path)
            tree = git(fixture, "write-tree").decode().strip()
            return git(fixture, "commit-tree", tree, "-m", "Isolated schema fixture", env=env).decode().strip()
        checkpoint = fixture_commit(READY_PATH, packet)
        claim = {"phase":"ready", "checkpoint":{"commit":checkpoint, "path":READY_PATH},
                 "generation":1, "run_id":"local-reader-fixture"}
        approval = fixture_commit(prod["OPERATIONS"], json.dumps({"tasks":{TASK:claim}}).encode())
        release = {"packet":f"https://github.com/tharunekam/math-work/blob/{checkpoint}/{READY_PATH}",
                   "head":ready["fork_head"], "base":ready["upstream_base"], "branch":ready["fork_branch"],
                   "file_count":5, "task":TASK, "claim_commit":approval}
        opted = fixture_commit(prod["VERIFIED_FORK"], json.dumps(release).encode())
        batches = {"batch/w116-erdos107-two-positive-signs":
                   {"verified_fork":True,"head":"37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8",
                    "base":"bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5"}}
        prod["load_verified_fork"](fixture, oma_repo, opted, batches)
        entry = batches[ready["fork_branch"]]
        if not (entry["release_current"] and entry["head"] == ready["fork_head"] and len(entry["files"]) == 5
                and not batches["batch/w116-erdos107-two-positive-signs"]["release_current"]):
            raise ValueError("Production reader did not select the fixture's five-file entry")
        return {"production_function":"load_verified_fork","publisher_blob":PUBLISHER_BLOB,
                "verified_candidate":READY_BLOB,"head":entry["head"],"source_files":len(entry["files"]),
                "approvals":"temporary local fixtures","live_owner_custody_checked":False,
                "live_priority_checked":False,"live_enrollment_performed":False}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("math_work", type=Path, help="local repository containing the real evidence and pinned publisher blob")
    ap.add_argument("oma", type=Path, help="local bare or regular repository after replaying the owner's real bundle")
    ap.add_argument("ready_candidate", type=Path)
    ap.add_argument("--publisher-file", type=Path, help="pinned production source when its Git object is in a separate checkout")
    args = ap.parse_args()
    print(json.dumps(native_replay(args.math_work.resolve(), args.oma.resolve(), args.ready_candidate.resolve(), args.publisher_file), indent=2))
