"""Compress and independently replay every original population-22 certificate."""
import argparse
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import struct
import subprocess
import time
import zipfile

from replay_duals import verify

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE / "full22-original.json").read_bytes())
PREFIX = "research/math-fleet/workers/w382/forest/full22"
BRANCH = "research/math-fleet/w382"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def api(path, payload=None):
    command = ["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"]
    arguments = {}
    if payload is not None:
        command += ["--method", "POST", "--input", "-"]
        arguments["input"] = json.dumps(payload).encode()
    return json.loads(subprocess.check_output(command, **arguments))


def build_range(output, index):
    output.mkdir(parents=True, exist_ok=True)
    subdivisions = MANIFEST["parts_per_archive"]
    assert 0 <= index < len(MANIFEST["records"]) * subdivisions
    original = MANIFEST["records"][index // subdivisions]
    subrange = index % subdivisions
    size = original["stop"] - original["first"]
    first = original["first"] + size * subrange // subdivisions
    stop = original["first"] + size * (subrange + 1) // subdivisions
    command = [
        "gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{original['artifact']}/zip",
    ]
    archive = subprocess.check_output(command)
    assert hashlib.sha256(archive).hexdigest() == original["zip_sha256"].removeprefix("sha256:")
    filename = f"physical-22-{original['lane']:02}.jsonl.gz"
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        candidates = [name for name in zipped.namelist() if PurePosixPath(name).name == filename]
        assert len(candidates) == 1
        compressed_original = zipped.read(candidates[0])
    assert len(compressed_original) == original["bytes"]
    assert hashlib.sha256(compressed_original).hexdigest() == original["archive_sha256"]
    source = output / "selected-original.jsonl"
    source_hash = hashlib.sha256()
    expected = []
    previous = -1
    count = 0
    with gzip.GzipFile(fileobj=io.BytesIO(compressed_original)) as stream, source.open("wb") as selected:
        for offset, line in enumerate(stream):
            source_hash.update(line)
            mask, _ = json.loads(line)
            assert type(mask) is int and previous < mask < 2**45 and mask.bit_count() == 22
            previous = mask
            if first <= original["first"] + offset < stop:
                selected.write(line)
                expected.append(mask)
            count += 1
    assert count == size and source_hash.hexdigest() == original["proof_sha256"]
    assert len(expected) == stop - first > 0

    target = output / "compressed.jsonl"
    compress = [
        "node", "--max-old-space-size=768", str(HERE / "compress_catalogue.mjs"),
        str(source), str(target), "22",
    ]
    start = time.monotonic()
    subprocess.run(compress, check=True)
    proposal = json.loads((output / "compression-stats.json").read_bytes())
    assert proposal["profiles"] == len(expected)
    assert proposal["compressed_sha256"] == digest(target)
    seen = 0

    def records():
        nonlocal seen
        with target.open("rb") as stream:
            for line in stream:
                record = json.loads(line)
                assert seen < len(expected) and record[0] == expected[seen]
                seen += 1
                yield record

    checked = verify(records(), population=22)
    assert seen == len(expected) == checked["profiles"]
    assert all(checked[key] == proposal[key] for key in ("nodes", "leaves"))
    archive_path = output / f"certificate-{index:02}.jsonl.gz"
    with target.open("rb") as plain, archive_path.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=3) as zipped:
            while chunk := plain.read(1024 * 1024):
                zipped.write(chunk)
    receipt = {
        "worker": os.environ["GITHUB_SHA"],
        "run": os.environ["GITHUB_RUN_ID"],
        "population": 22,
        "index": index,
        "parts": len(MANIFEST["records"]) * subdivisions,
        "first": first,
        "stop": stop,
        "original_source": MANIFEST["source"],
        "original_artifact": original["artifact"],
        "original_archive_sha256": original["archive_sha256"],
        "original_trace_sha256": original["proof_sha256"],
        "selected_source_sha256": digest(source),
        "compressed_sha256": proposal["compressed_sha256"],
        "compressed_archive_sha256": digest(archive_path),
        "compressed_archive_bytes": archive_path.stat().st_size,
        "proposal": proposal,
        "independent_integer_replay": checked,
        "command": compress,
        "seconds": time.monotonic() - start,
        "ordinary_kernel_replay": False,
    }
    receipt_path = output / f"receipt-{index:02}.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    return archive_path, receipt_path


def part(output, index):
    from publication import publish_verified

    archive_path, receipt_path = build_range(output, index)
    receipt = json.loads(receipt_path.read_bytes())
    message = (f"W382: independently replay population22 range "
               f"{receipt['first']}..{receipt['stop']}; 0 sorry")
    commit = publish_verified([archive_path, receipt_path], message, output)
    print(json.dumps(receipt | {"durable_commit": commit}, indent=2), flush=True)


def persist(paths, message):
    """Use a fresh parent and a non-force ref update for every publication attempt."""
    elements = []
    for path in paths:
        blob = api("git/blobs", {
            "encoding": "base64",
            "content": base64.b64encode(path.read_bytes()).decode("ascii"),
        })
        elements.append({
            "path": PREFIX + "/" + path.name,
            "mode": "100644", "type": "blob", "sha": blob["sha"],
        })
    for attempt in range(10):
        head = api("git/ref/heads/" + BRANCH)["object"]["sha"]
        parent = api("git/commits/" + head)
        directory = parent["tree"]["sha"]
        for component in PREFIX.split("/"):
            children = api("git/trees/" + directory)["tree"]
            child = next((entry for entry in children
                          if entry["path"] == component and entry["type"] == "tree"), None)
            if child is None:
                directory = None
                break
            directory = child["sha"]
        if directory is not None:
            present = {entry["path"]: entry["sha"] for entry in api("git/trees/" + directory)["tree"]}
            if all(present.get(path.name) == element["sha"]
                   for path, element in zip(paths, elements, strict=True)):
                return head
        tree = api("git/trees", {"base_tree": parent["tree"]["sha"], "tree": elements})
        commit = api("git/commits", {"message": message, "tree": tree["sha"], "parents": [head]})
        update = [
            "gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/git/refs/heads/{BRANCH}",
            "--method", "PATCH", "--input", "-",
        ]
        result = subprocess.run(update, input=json.dumps({
            "sha": commit["sha"], "force": False,
        }).encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode == 0:
            response = json.loads(result.stdout)
            assert response["object"]["sha"] == commit["sha"]
            verified = api("git/commits/" + commit["sha"])
            assert verified["tree"]["sha"] == tree["sha"] and verified["parents"][0]["sha"] == head
            return commit["sha"]
        current = api("git/ref/heads/" + BRANCH)["object"]["sha"]
        if current == commit["sha"]:
            return commit["sha"]
        if current == head:
            raise RuntimeError(result.stderr.decode())
        time.sleep(min(2 ** attempt, 10))
    raise RuntimeError("publication could not acquire a fresh non-force branch update")


def join(output):
    total_parts = len(MANIFEST["records"]) * MANIFEST["parts_per_archive"]
    receipts = [json.loads((output / f"receipt-{index:02}.json").read_bytes())
                for index in range(total_parts)]
    previous = 0
    for index, receipt in enumerate(receipts):
        assert receipt["worker"] == os.environ["GITHUB_SHA"]
        assert receipt["run"] == os.environ["GITHUB_RUN_ID"]
        assert receipt["population"] == 22 and receipt["index"] == index
        assert receipt["parts"] == total_parts and receipt["first"] == previous
        assert receipt["stop"] > previous
        assert receipt["independent_integer_replay"]["profiles"] == receipt["stop"] - previous
        archive = output / f"certificate-{index:02}.jsonl.gz"
        assert digest(archive) == receipt["compressed_archive_sha256"]
        assert archive.stat().st_size == receipt["compressed_archive_bytes"]
        previous = receipt["stop"]
    assert previous == MANIFEST["profiles"]
    catalogue_hash = hashlib.sha256()
    previous_mask = -1
    seen = 0

    def records():
        nonlocal previous_mask, seen
        for receipt in receipts:
            proof_hash = hashlib.sha256()
            local_count = 0
            archive = output / f"certificate-{receipt['index']:02}.jsonl.gz"
            with gzip.open(archive, "rb") as stream:
                for line in stream:
                    proof_hash.update(line)
                    mask, tree = json.loads(line)
                    assert previous_mask < mask
                    previous_mask = mask
                    catalogue_hash.update(struct.pack("<Q", mask))
                    local_count += 1
                    seen += 1
                    yield mask, tree
            assert local_count == receipt["stop"] - receipt["first"]
            assert proof_hash.hexdigest() == receipt["compressed_sha256"]

    checked = verify(records(), population=22)
    assert seen == MANIFEST["profiles"] == checked["profiles"]
    assert catalogue_hash.hexdigest() == MANIFEST["catalogue_sha256"]
    for key in ("nodes", "leaves", "weighted_rows"):
        assert checked[key] == sum(row["independent_integer_replay"][key] for row in receipts)
    result = {
        "worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
        "original_source": MANIFEST["source"],
        "population": 22, "catalogue_sha256": catalogue_hash.hexdigest(),
        "parts": total_parts, "independent_integer_replay": checked,
        "original_nodes": sum(row["proposal"]["original_nodes"] for row in receipts),
        "original_leaves": sum(row["proposal"]["original_leaves"] for row in receipts),
        "ordinary_kernel_replay": False,
        "scope": "Every member of the exact original 265779-prefix catalogue has a replayed geometric proof of the total upper40 bound.",
        "remaining": [
            "Ordinary-kernel replay of the compressed case certificates.",
            "Ordinary-kernel completeness of the population22 catalogue.",
            "The complete population21 obligation.",
        ],
    }
    path = output / "complete.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    files = [path] + sorted(output.glob("receipt-*.json")) + sorted(output.glob("certificate-*.jsonl.gz"))
    from publication import publish_verified
    commit = publish_verified(files, "W382: preserve all265779 compressed22 certificates and independent replay; 0 sorry", output)
    print(json.dumps(result | {"durable_commit": commit}, indent=2), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="mode", required=True)
    segment = commands.add_parser("part")
    segment.add_argument("output", type=Path)
    segment.add_argument("index", type=int)
    commands.add_parser("join").add_argument("output", type=Path)
    arguments = parser.parse_args()
    if arguments.mode == "part":
        part(arguments.output.resolve(), arguments.index)
    else:
        join(arguments.output.resolve())
