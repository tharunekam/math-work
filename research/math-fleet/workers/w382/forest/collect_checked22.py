"""Recover original checked range sources and join their independently verified objects."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tarfile
import tempfile
import time

from check_full22 import (BASE_ID, COMPILER, NAMESPACE, artifact, assemble, configure, digest,
                          load_base, package, read_json, zip_entry)
from compress_catalogue import MANIFEST, PREFIX

RUN = 47640793698
SOURCE = "90c1125afdcd7e8f3b1c4a9347c358ba22483bbf"
LIMIT = 4 * 1024 * 1024
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def stage(name, data):
    blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    endpoint = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/git/blobs"
    payload = json.dumps({"encoding": "base64", "content": base64.b64encode(data).decode()})
    for attempt in range(4):
        result = subprocess.run(["gh", "api", endpoint, "--method", "POST", "--input", "-"],
                                input=payload, capture_output=True, text=True)
        if result.returncode == 0:
            assert json.loads(result.stdout)["sha"] == blob
            break
        message = result.stderr + result.stdout
        if not re.search(r"HTTP 50[0234]|timed? ?out|TLS handshake timeout", message, re.I):
            raise RuntimeError(f"Git blob upload failed for {name}: {message[-800:]}")
        # Creating an identical Git object is idempotent. A failed response can follow a successful write.
        readback = subprocess.run(["gh", "api", endpoint + "/" + blob, "--jq", ".sha"],
                                  capture_output=True, text=True)
        if readback.returncode == 0:
            assert readback.stdout.strip() == blob
            break
        if attempt == 3 or not re.search(r"HTTP (?:404|50[0234])|timed? ?out",
                                         readback.stderr + readback.stdout, re.I):
            raise RuntimeError(f"Unconfirmed Git blob for {name}: {readback.stderr[-800:]}")
        time.sleep(3 * 2**attempt)
    return {"path": PREFIX + "/checked/" + name, "blob": blob, "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}


def collect(index, output, objects=None, version=None):
    assert 0 <= index < 24
    label = f"Full22Part{index:02}"
    root = label + "Catalogue"
    name = f"kernel22-part-{index:02}"
    raw, metadata = artifact(RUN, f"full22-kernel-part-{index}", SOURCE, wait=False)
    inner = zip_entry(raw, name + ".tar.gz")
    del raw
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        fingerprint = {}
        names = set()
        object_bytes = 0
        with tarfile.open(fileobj=io.BytesIO(inner), mode="r|gz") as archive:
            for member in archive:
                file = member.name
                assert member.isfile() and Path(file).name == file and file not in names
                assert file.startswith((label, "Audit" + label, name, f"kernel22-words-{index:02}"))
                names.add(file)
                path = directory / file
                if path.suffix == ".olean":
                    object_bytes += member.size
                    handle = archive.extractfile(member)
                    if objects is None:
                        fingerprint[file] = hashlib.file_digest(handle, "sha256").hexdigest()
                    else:
                        destination = objects / file
                        assert not destination.exists()
                        with destination.open("xb") as stream:
                            shutil.copyfileobj(handle, stream)
                        fingerprint[file] = digest(destination)
                else:
                    with path.open("xb") as stream:
                        shutil.copyfileobj(archive.extractfile(member), stream)
                    if path.suffix == ".lean":
                        fingerprint[file] = digest(path)
        del inner
        original = directory / (name + ".json")
        receipt = read_json(original)
        assert receipt["worker"] == SOURCE and COMPILER in receipt["compiler"]
        assert "4.33.1" in receipt["compiler"] and (version is None or version == receipt["compiler"])
        assert receipt["exit_status"] == 0 and receipt["index"] == index and receipt["parts"] == 24
        assert receipt["root"] == root and receipt["files"] == fingerprint
        assert receipt["base_artifact"] == BASE_ID
        cuts = MANIFEST["parts_per_archive"]
        lane, slot = divmod(index, cuts)
        record = MANIFEST["records"][lane]
        first, stop = (record["first"] + (record["stop"] - record["first"]) * p // cuts
                       for p in (slot, slot + 1))
        assert (first, stop) == (receipt["first"], receipt["stop"])
        assert receipt["original_artifact"] == record["artifact"]
        assert receipt["original_trace_sha256"] == record["proof_sha256"]
        count = stop - first
        assert receipt["numeric"]["profiles"] == count
        groups = [label + f"Group{i:04}" for i in range((count + 15) // 16)]
        assert receipt["groups"] == groups
        for module in [*groups, root]:
            for suffix in (".lean", ".olean", ".log", ".command"):
                assert module + suffix in names
            command = read_json(directory / (module + ".command"))
            assert command[1:] == ["-j1", "-o", module + ".olean", module + ".lean"]
            assert not re.search(r"(?m)\b(?:warning|error):", (directory / (module + ".log")).read_text())
        audit = "Audit" + label
        assert read_json(directory / (audit + ".command"))[1:] == ["--json", audit + ".lean"]
        seen = {}
        for line in (directory / (audit + ".jsonl")).read_text().splitlines():
            message = json.loads(line)
            assert message["severity"] == "information"
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                                 message["data"].strip())
            assert match and match[1] not in seen
            seen[match[1]] = sorted(s.strip() for s in (match[2] or "").split(",") if s.strip())
        assert seen == receipt["axioms"] and all(set(xs) <= ALLOWED for xs in seen.values())
        assert set(seen) == {NAMESPACE + root + "." + s for s in ("aligned", "family", "upper")}
        words = (directory / f"kernel22-words-{index:02}.bin").read_bytes()
        assert len(words) == 8 * count and hashlib.sha256(words).hexdigest() == receipt["words_sha256"]
        masks = [w for w, in struct.iter_unpack("<Q", words)]
        assert all(w.bit_count() == 22 and w < 2**45 for w in masks) and masks == sorted(set(masks))
        row = {"index": index, "first": first, "stop": stop, "profiles": count, "root": root,
               "groups": len(groups), "run": RUN, "producer": SOURCE, "artifact": metadata["id"],
               "archive_sha256": metadata["digest"], "archive_bytes": metadata["size_in_bytes"],
               "object_bytes": object_bytes, "original_receipt_sha256": digest(original),
               "compiler": receipt["compiler"], "axioms": seen, "numeric": receipt["numeric"],
               "words_sha256": receipt["words_sha256"], "range_kernel_exit_status": 0,
               "catalogue_completeness_kernel_verified": False, "full_upper40_kernel_verified": False}
        if objects is None:
            capsule = package(output, name + "-sources.tar.gz", list(directory.iterdir()))
            row["source_archive_sha256"] = digest(capsule)
            row["source_archive_bytes"] = capsule.stat().st_size
            pieces = []
            with capsule.open("rb") as stream:
                while part := stream.read(LIMIT):
                    pieces.append(stage(capsule.name + f".{len(pieces):03}", part))
            row["source_archive_parts"] = pieces
            row["original_receipt"] = stage(name + ".json", original.read_bytes())
            summary = output / (name + "-recovery.json")
            summary.write_text(json.dumps(row, indent=2) + "\n")
            row["recovery_manifest"] = stage(summary.name, summary.read_bytes())
            print("VERIFIED_ORIGINAL_RANGE " + json.dumps(row, sort_keys=True), flush=True)
        return row, words


def join(output, executable):
    stock, version = configure(executable.resolve())
    build, _, base = load_base(output, version)
    catalogue = hashlib.sha256()
    rows = []
    previous = 0
    previous_mask = -1
    for index in range(24):
        row, words = collect(index, output, build, version)
        assert row["first"] == previous and previous_mask < struct.unpack_from("<Q", words)[0]
        previous, previous_mask = row["stop"], struct.unpack_from("<Q", words, len(words)-8)[0]
        catalogue.update(words)
        rows.append(row)
    assert previous == 265779 and catalogue.hexdigest() == MANIFEST["catalogue_sha256"]
    root = "Full22Catalogue"
    assemble([row["root"] for row in rows], build, root)
    source = build / (root + ".lean")
    text = source.read_text()
    end = "end " + NAMESPACE + root
    assert text.count(end) == 1
    text = "import AdjacentBank\n" + text.replace(end,
        "theorem upper {s : Nat → Bool} (free : Free s 90) (member : mask s 0 45 ∈ words) :\n"
        "    count s 0 90 ≤ 40 := family bounds_sound free member\n\n" + end)
    source.write_text(text)
    stock.kernel(build, root)
    exports = stock.audit(build, "AuditFull22Catalogue",
                          [(root, NAMESPACE + root + "." + k) for k in ("family", "upper")])
    result = {"profiles": previous, "catalogue_sha256": catalogue.hexdigest(), "parts": rows,
              "base_artifact": base["id"], "run": os.environ["GITHUB_RUN_ID"],
              "worker": os.environ["GITHUB_SHA"], "compiler": version, "axioms": exports,
              "scope": "Every member of the exact population22 list implies total count at most 40.",
              "complete_catalogue_case_bounds_kernel_verified": True,
              "catalogue_completeness_kernel_verified": False, "full_upper40_kernel_verified": False,
              "exit_status": 0}
    path = build / "kernel22-complete.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    package(output, "kernel22-join.tar.gz", [path] + [p for p in build.iterdir()
            if p.stem in (root, "AuditFull22Catalogue")])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("part", "join"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--index", type=int)
    parser.add_argument("--executable", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if args.mode == "part":
        collect(args.index, args.output)
    else:
        join(args.output, args.executable)
