"""Recover an exact original range or join all physically replayed population-21 ranges."""
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import struct
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE.parent / "erasures/progress21/all-35-hosted.json").read_bytes())
LANES = sorted((row for row in MANIFEST["records"] if row["population"] == 21), key=lambda row: row["lane"])


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def fetch_lane(index, directory):
    original = LANES[index]
    assert 0 <= index < 32 and original["lane"] == index and original["worker"] == MANIFEST["source"]
    directory.mkdir(parents=True, exist_ok=True)
    archive = directory / "original.zip"
    with archive.open("xb") as stream:
        subprocess.run(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{original['artifact']}/zip"],
                       stdout=stream, check=True)
    assert "sha256:" + digest(archive) == original["zip_sha256"]
    expected = f"physical-21-{index:02}.jsonl.gz"
    with zipfile.ZipFile(archive) as container:
        matches = [info for info in container.infolist() if PurePosixPath(info.filename).name == expected]
        assert len(matches) == 1 and matches[0].file_size == original["bytes"]
        with container.open(matches[0]) as source, (directory / "original.jsonl.gz").open("xb") as target:
            while chunk := source.read(1024*1024):
                target.write(chunk)
    assert digest(directory / "original.jsonl.gz") == original["archive_sha256"]


def join(directory):
    current = 0
    previous = -1
    catalogue = hashlib.sha256()
    totals = {key: 0 for key in ("profiles", "nodes", "leaves", "distinctNodes", "distinctDuals")}
    minimum = None
    segments = []
    for lane, source in enumerate(LANES):
        segment = directory / f"indexed21-lane-{lane}"
        receipt_path = segment / f"lane-{lane:02}.json"
        receipt = json.loads(receipt_path.read_bytes())
        assert receipt["runner_source"] == os.environ["GITHUB_SHA"] and receipt["runner_id"] == os.environ["GITHUB_RUN_ID"]
        assert receipt["population"] == 21 and receipt["lane"] == source["lane"] == lane
        assert receipt["source"] == MANIFEST["source"] and receipt["original_artifact"] == source["artifact"]
        assert receipt["original_archive_sha256"] == source["archive_sha256"]
        assert receipt["original_proof_sha256"] == source["proof_sha256"]
        assert receipt["first"] == source["first"] == current
        for key in totals:
            totals[key] += receipt["totals"][key]
        margin = receipt["minimumStrictMargin"]
        assert margin >= 1
        minimum = min(minimum, margin) if minimum is not None else margin
        lane_hash = hashlib.sha256()
        for part in receipt["ranges"]:
            assert part["first"] == current < part["stop"] and part["stop"] <= source["stop"]
            assert part["file"] == f"range-{current:07}.jsonl.gz"
            archive = segment / part["file"]
            assert archive.stat().st_size == part["bytes"] and digest(archive) == part["sha256"]
            rows_hash = hashlib.sha256()
            blocks = 0
            with gzip.open(archive, "rb") as stream:
                for line in stream:
                    rows_hash.update(line)
                    block = json.loads(line)
                    assert block["population"] == 21
                    blocks += 1
                    for word, root in block["roots"]:
                        assert type(word) is int and previous < word < 2**45 and word.bit_count() == 21
                        assert type(root) is int and 0 <= root < len(block["nodes"])
                        previous = word
                        encoded = struct.pack("<Q", word)
                        catalogue.update(encoded)
                        lane_hash.update(encoded)
                        current += 1
            assert blocks == part["blocks"] and current == part["stop"]
            assert rows_hash.hexdigest() == part["uncompressed_sha256"]
        assert current == receipt["stop"] == source["stop"]
        assert lane_hash.hexdigest() == receipt["mask_segment_sha256"]
        segments.append({"lane": lane, "first": source["first"], "stop": current,
                         "receipt_sha256": digest(receipt_path), "parts": len(receipt["ranges"])})
    expected = MANIFEST["totals"]["21"]
    assert len(segments) == 32 and current == expected["checked"] == totals["profiles"] == 8281508
    assert catalogue.hexdigest() == LANES[0]["catalogue_sha256"]
    assert totals["nodes"] == expected["nodes"] and totals["leaves"] == expected["leaves"]
    result = {"worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
              "original": MANIFEST["source"], "catalogue_sha256": catalogue.hexdigest(),
              "minimum_strict_margin": minimum, "segments": segments, "totals": totals,
              "integer_certificate_complete": True, "ordinary_kernel_complete": False}
    (directory / "indexed21-complete.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    if sys.argv[1] == "fetch":
        fetch_lane(int(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "join":
        join(Path(sys.argv[2]))
    else:
        raise ValueError("expected fetch or join")
