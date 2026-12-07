"""Preserve the exact original five-file stock archive on its owning worker."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
from urllib.request import Request, urlopen
from zipfile import ZipFile

REPOSITORY = Path.cwd() / "work"
BRANCH = "research/math-fleet/w843"
TARGET = "research/math-fleet/workers/w843/verification/stock-five-47736269995"
EXPECTED_SHA256 = "f3f3a681b009032aded0e21babe0dfdb8031d5064f36ca41bb6a6996986dd60e"
ORIGINAL_WORKER = "69dcc6b64b0d834dd4c3cab1b7f84ef68d2fb5a2"
EXPECTED_VERDICTS = {
    "Reduction": "accepted", "H1": "accepted", "H2": "accepted",
    "H3": "accepted", "H4": "rejected",
}
EXPECTED_SOURCES = {
    "Reduction": "7bc180ef7c9a51bdaa8c9cdb8df80011370f6d9c5b0dae8edbb66e15cc0e8490",
    "H1": "318dd55a4f26543a867b6ddd211ef3dbe6cdb828125736f916f475d73ed719a7",
    "H2": "51872aa736ca2c896ac121a47238ee51fe51912b68ba246cdc48d27f3a9acebc",
    "H3": "5125abf0a087f618f1e5a3274d7cd46805d232d41dfc0ab5f65d4fd17ba64ef3",
    "H4": "f470da8b777fb8fe3dafdf87ff5a682a95af918d4cd8218d14f22b397f6f9507",
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(*args, check=True):
    result = subprocess.run(
        ["git", "-C", str(REPOSITORY), *args],
        capture_output=True, text=True, check=check,
    )
    return result.stdout.strip() if check else result


def main():
    packet = Path(os.environ["RUNNER_TEMP"]) / "w843-stock-five-original.zip"
    request = Request(
        "https://nightly.link/tharunekam/math-work/actions/artifacts/16031413992.zip",
        headers={"User-Agent": "W843 original stock-verdict preservation"},
    )
    with urlopen(request, timeout=90) as response:
        packet.write_bytes(response.read())
    archive = packet.read_bytes()
    if len(archive) != 160612 or digest(archive) != EXPECTED_SHA256:
        raise ValueError("original artifact identity differs")
    with ZipFile(packet) as zipped:
        if zipped.testzip() is not None:
            raise ValueError("original ZIP failed CRC verification")
        entries = {
            info.filename: zipped.read(info)
            for info in zipped.infolist() if not info.is_dir()
        }
    if len(entries) != 41:
        raise ValueError("original archive file inventory differs")
    for name in entries:
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or "\\" in name:
            raise ValueError("unsafe original archive path")
    clean = json.loads(entries["clean-tree.json"])
    actual = {}
    for name, verdict in EXPECTED_VERDICTS.items():
        raw = entries[name + "-verdict.json"]
        checked = json.loads(raw)
        source = clean["files"][name]
        if checked["verdict"] != verdict or checked["file"] != source["path"]:
            raise ValueError("original checker verdict differs for " + name)
        if source["sha256"] != EXPECTED_SOURCES[name]:
            raise ValueError("original checked source differs for " + name)
        status = int(entries[name + ".exit"])
        if (status == 0) != (verdict == "accepted"):
            raise ValueError("original process status differs for " + name)
        reports = re.findall(
            r"'([^']+)' depends on axioms: \[([^\]]*)\]", checked["log"]
        )
        relevant = [text for theorem, text in reports if theorem == checked["theorem"]]
        if len(relevant) != 1:
            raise ValueError("missing exact theorem axiom report for " + name)
        axioms = {word.strip() for word in relevant[0].split(",") if word.strip()}
        if verdict == "accepted" and axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("unexpected accepted axioms for " + name)
        actual[name] = {
            "verdict": verdict,
            "exit": status,
            "file": checked["file"],
            "target": checked["target"],
            "prerequisite": checked["prerequisite"],
            "theorem": checked["theorem"],
            "axioms": sorted(axioms),
            "source_sha256": source["sha256"],
            "receipt_sha256": digest(raw),
        }
    if "version 4.33.1" not in entries["lean-version.txt"].decode():
        raise ValueError("original Lean version differs")
    record = {
        "status": "ORIGINAL_ZIP_AND_FIVE_RAW_VERDICTS_VERIFIED",
        "run": 47736269995,
        "job": 146356930963,
        "worker": ORIGINAL_WORKER,
        "artifact": 16031413992,
        "bytes": len(archive),
        "sha256": EXPECTED_SHA256,
        "observed_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "collector_worker": os.environ["GITHUB_SHA"],
        "files": actual,
        "entries": {
            name: {"bytes": len(raw), "sha256": digest(raw)}
            for name, raw in sorted(entries.items())
        },
    }
    output = Path.cwd() / "result"
    output.mkdir(exist_ok=True)
    git("config", "user.name", "Math Fleet")
    git("config", "user.email", "math-fleet@users.noreply.github.com")
    additions = {"original.zip": archive}
    additions.update({"raw/" + name: raw for name, raw in entries.items()})
    additions["verified.json"] = (json.dumps(record, indent=2) + "\n").encode()
    for attempt in range(6):
        git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
        baseline = git("rev-parse", "FETCH_HEAD")
        git("checkout", "--quiet", "--detach", baseline)
        destination = REPOSITORY / TARGET
        existing = destination / "original.zip"
        if existing.is_file():
            if digest(existing.read_bytes()) != EXPECTED_SHA256:
                raise ValueError("existing original archive differs")
            for name, raw in entries.items():
                if (destination / "raw" / name).read_bytes() != raw:
                    raise ValueError("existing original member differs")
            published = {"commit": baseline, "already_preserved": True}
            break
        for name, raw in additions.items():
            path = destination / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        paths = sorted(TARGET + "/" + name for name in additions)
        git("add", "--sparse", "--", *paths)
        if sorted(git("diff", "--cached", "--name-only").splitlines()) != paths:
            raise ValueError("staged files extend beyond the original artifact")
        git(
            "commit", "--quiet", "-m",
            "Erdos687: preserve original R2/H1/H2/H3 acceptances and the exact H4 diagnostic",
        )
        committed = git("rev-parse", "HEAD")
        result = git("push", "--porcelain", "origin", "HEAD:refs/heads/" + BRANCH, check=False)
        if result.returncode == 0:
            git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
            actual_blob = git("rev-parse", "FETCH_HEAD:" + TARGET + "/original.zip")
            expected_blob = hashlib.sha1(
                b"blob " + str(len(archive)).encode() + b"\0" + archive
            ).hexdigest()
            if actual_blob != expected_blob:
                raise ValueError("durable original archive readback differs")
            published = {"commit": committed, "readback": git("rev-parse", "FETCH_HEAD")}
            break
        if not any(
            word in result.stderr.lower()
            for word in ("fetch first", "non-fast-forward", "stale", "rejected")
        ):
            raise RuntimeError(result.stderr[:800])
    else:
        raise RuntimeError("the worker advanced during all six guarded retries")
    record["publication"] = published
    (output / "archive-verification.json").write_text(
        json.dumps(record, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(record, sort_keys=True))


if __name__ == "__main__":
    main()
