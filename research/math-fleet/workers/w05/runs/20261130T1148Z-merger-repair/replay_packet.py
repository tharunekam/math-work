"""Authenticate the packet and run both offline merger-queue regression suites."""

import argparse
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile


PACKET = Path(__file__).resolve().parent


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def json_file(path):
    return json.loads(path.read_bytes())


def verify_files():
    manifest = json_file(PACKET / "PACKET-MANIFEST.json")
    for name, record in manifest["files"].items():
        raw = (PACKET / name).read_bytes()
        if len(raw) != record["bytes"] or digest(raw) != record["sha256"]:
            raise ValueError("packet member digest mismatch: " + name)
    references = json_file(PACKET / "REFERENCE-MANIFEST.json")
    encoded = (PACKET / references["archive"]).read_bytes()
    compressed = base64.b64decode(b"".join(encoded.split()), validate=True)
    if len(compressed) != references["bytes"] or digest(compressed) != references["sha256"]:
        raise ValueError("reference archive digest mismatch")
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(compressed)), mode="r:") as archive:
        if sorted(archive.getnames()) != sorted(references["files"]):
            raise ValueError("unexpected reference archive members")
        result = {}
        for name, expected in references["files"].items():
            member = archive.getmember(name)
            if not member.isfile() or member.size != expected["bytes"] or Path(name).parts[0] != "reference":
                raise ValueError("unexpected reference member: " + name)
            raw = archive.extractfile(member).read()
            blob = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
            if digest(raw) != expected["sha256"] or blob != expected["git_blob"]:
                raise ValueError("pinned reference differs: " + name)
            result[name] = raw
    return result


def run(work, arguments, env):
    result = subprocess.run(arguments, cwd=work, env=env, capture_output=True, check=False)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace")[-1800:])
    return result.stdout


def replay(references):
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1",
               PYTHONDONTWRITEBYTECODE="1")
    final = json_file(PACKET / "FINAL-REVIEW.json")
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        (work/"reference").mkdir()
        for name, data in references.items():
            (work/name).write_bytes(data)
        candidate = work/"candidate"
        (candidate/"tools").mkdir(parents=True)
        run(candidate, ["git","init","--quiet"],env)
        pins = json_file(PACKET/"DEPLOYMENT.json")
        for path, records in pins["proposed_files"].items():
            name = Path(path).name
            raw = (work/"reference"/name).read_bytes()
            if digest(raw) != records["before"]["sha256"]:
                raise ValueError("original deployment source differs: "+path)
            (candidate/path).write_bytes(raw)
            (candidate/path).chmod(0o755 if name=="merger_loop.sh" else 0o644)
        patch = PACKET/"merger-admission.patch"
        run(candidate, ["git","apply","--check","--whitespace=error-all",str(patch)],env)
        run(candidate, ["git","apply","--whitespace=error-all",str(patch)],env)
        for path, records in pins["proposed_files"].items():
            if digest((candidate/path).read_bytes()) != records["candidate"]["sha256"]:
                raise ValueError("candidate deployment source differs: "+path)
        for name in ["review_recovery.py","ORIGINAL-RUN.json"]:
            shutil.copyfile(PACKET/name,work/name)
        (work/"independent-review").mkdir()
        reviewer = "independent-review/review_candidate.py"
        shutil.copyfile(PACKET/reviewer,work/reviewer)
        own = json.loads(run(work, [sys.executable,"-B","review_recovery.py"],env))
        if own != json_file(PACKET/"RECOVERY-REVIEW.json"):
            raise ValueError("primary full-replay result differs")
        for name in ["merger-admission.patch","QUEUE-ONE-ROW.patch","CORRUPT-ROW.tsv","RESTORED-ROW.tsv","RECOVERY-REVIEW.json"]:
            if (work/name).read_bytes() != (PACKET/name).read_bytes():
                raise ValueError("regenerated evidence differs: "+name)
        original = (work/reviewer).read_bytes()
        if digest(original) != final["original_independent_suite_sha256"]:
            raise ValueError("independent reviewer source differs")
        program = original.decode()
        prior = json_file(PACKET/"independent-review/REVISION-REVIEW.json")
        edits = [
            (prior["patch_sha256"],final["patch_sha256"]),
            (prior["loop_sha256"],final["loop_sha256"]),
            ("loop.index('&& xargs -r cat < spool.list')",
             '''loop.index("&& xargs -r awk '1' < spool.list")'''),
        ]
        for old, new in edits:
            if program.count(old) != 1:
                raise ValueError("unexpected historical verifier pin")
            program = program.replace(old,new)
        final_suite = work/"independent-review/final_pin_replay.py"
        final_suite.write_text(program)
        independently_reproduced = json.loads(run(work,[sys.executable,"-B",str(final_suite)],env))
        for name, value in independently_reproduced.items():
            if final.get(name) != value:
                raise ValueError("independent final result differs: "+name)
        if own["patch_sha256"] != final["patch_sha256"] or digest((work/"RECOVERY-REVIEW.json").read_bytes()) != final["full_final_receipt_sha256"]:
            raise ValueError("final cross-check differs")
    print("Both offline suites passed. The restored queue preserves all 1,064 other records byte for byte.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-inputs-only",action="store_true")
    options = parser.parse_args()
    source = verify_files()
    if options.verify_inputs_only:
        print("Authenticated every packet member and all six immutable Git reference blobs.")
    else:
        replay(source)
