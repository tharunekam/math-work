"""Verify the original regional object archive against its archived Lean sources and kernel receipts."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
from urllib.request import Request, urlopen
import zipfile

RUNS = {
    0: (
        47513623053,
        "4557631c7c6fbfc186defb9ea86e2956fcac00be",
        "05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c",
        694,
        9428,
        138923,
    ),
    4: (
        47504628742,
        "714ab04e4cc7c0cf7dfdd2557211b7bf366a25d4",
        "22cd9340d733b6b78b0b300a0a528494b0d0c885",
        152,
        2000,
        28872,
    ),
    8: (
        47499932264,
        "973b72689a4955ae2b7fd67d7f48f8af137a3bb7",
        "973b72689a4955ae2b7fd67d7f48f8af137a3bb7",
        283,
        3134,
        51287,
    ),
}
BRIDGE = "779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3"
ARCHIVES = {
    0: "514ce4a1474f50ae4ebd9855f4bb379842c7929c7afeba386043e4a57d4d5e94",
    4: "1572ced4e1d4fa8765d349ba5682f8545f60dee7a79bf7698b3dcd2ca8a4ccdd",
    8: "d07d44c88983a310c597773e6a7360da12c8d193127b8ef3de365bce7d8fbae4",
}
DIGEST = lambda b: hashlib.sha256(b).hexdigest()


def hash_file(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def copy_hash(source, dest):
    hashed = hashlib.sha256()
    length = 0
    while piece := source.read(1024 * 1024):
        dest.write(piece)
        hashed.update(piece)
        length += len(piece)
    return length, hashed.hexdigest()


def original_url(metadata):
    reference_file = os.environ.get("W113_AUTHENTICATED_ZIP_URLS")
    original = f'https://nightly.link/tharunekam/math-work/actions/artifacts/{int(metadata["id"])}.zip'
    if not reference_file:
        return original
    from urllib.parse import urlsplit
    entry = json.loads(Path(reference_file).read_bytes())[str(metadata["id"])]
    assert entry["bytes"] == metadata["size_in_bytes"] and entry["digest"] == metadata["digest"]
    locator = urlsplit(entry["url"])
    assert locator.scheme == "https" and (locator.hostname or "").endswith(".oaiusercontent.com")
    return entry["url"]


def download_exact(metadata, destination, chunk_size=8 * 1024 * 1024):
    """Read bounded explicit ranges and verify one digest across all original ZIP bytes."""
    from concurrent.futures import ThreadPoolExecutor
    from http.client import IncompleteRead
    from time import sleep
    from urllib.parse import urlsplit

    origin = original_url(metadata)
    size = metadata["size_in_bytes"]
    if os.environ.get("W113_AUTHENTICATED_ZIP_URLS"):
        request = Request(origin, headers={"User-Agent": "W113 registered original object readback"})
        with urlopen(request, timeout=80) as response, destination.open("wb") as target:
            count, digest = copy_hash(response, target)
        if count != size or "sha256:" + digest != metadata["digest"]:
            raise ValueError("Authenticated original ZIP differs from its registered raw bytes")
        return

    def get_range(start, address):
        stop = min(size, start + chunk_size)
        interval = f"bytes={start}-{stop - 1}"
        headers = {
            "Range": interval,
            "x-ms-range": interval,
            "Accept-Encoding": "identity",
            "User-Agent": "W113 native object export readback",
        }
        for attempt in range(3):
            try:
                with urlopen(Request(address, headers=headers), timeout=65) as response:
                    correct_range = f"bytes {start}-{stop - 1}/{size}"
                    if response.status != 206 or response.headers.get("Content-Range") != correct_range:
                        raise ValueError("Storage returned a different ZIP byte range")
                    actual = response.url
                    block = response.read(stop - start + 1)
                if len(block) != stop - start:
                    raise ValueError("Truncated original ZIP byte range")
                return block, actual
            except (OSError, IncompleteRead, ValueError):
                if attempt == 2:
                    raise
                address = origin
                sleep(attempt + 1)

    first, redirected = get_range(0, origin)
    host = urlsplit(redirected).hostname or ""
    address = redirected if host.endswith(".blob.core.windows.net") else origin
    total = hashlib.sha256()
    workers = 4
    with destination.open("wb") as target, ThreadPoolExecutor(max_workers=workers) as pool:
        target.write(first)
        total.update(first)
        for start in range(chunk_size, size, workers * chunk_size):
            offsets = range(start, min(size, start + workers * chunk_size), chunk_size)
            futures = [pool.submit(get_range, offset, address) for offset in offsets]
            for future in futures:
                block, _ = future.result()
                target.write(block)
                total.update(block)
    if destination.stat().st_size != size or "sha256:" + total.hexdigest() != metadata["digest"]:
        raise ValueError("Complete original ZIP differs from its registered GitHub artifact")


def sources(path, region):
    assert hash_file(path) == ARCHIVES[region]
    names = {}
    members = set()
    manifest = None
    with tarfile.open(path, "r|xz") as tar:
        for member in tar:
            if member.name in members:
                raise ValueError("Duplicate member in the original native source archive")
            members.add(member.name)
            if member.name == "manifest.json":
                assert member.isfile()
                manifest = json.load(tar.extractfile(member))
            elif member.name.endswith(".lean"):
                assert member.isfile() and Path(member.name).name == member.name
                names[member.name[:-5]] = hashlib.file_digest(
                    tar.extractfile(member), "sha256"
                ).hexdigest()
    assert manifest is not None
    assert names == {key[:-5]: value for key, value in manifest["file_sha256"].items()}
    assert len(manifest["modules"]) == RUNS[region][3]
    names["H1Bridge"] = BRIDGE
    return manifest, names


def tar_object_hashes(zstd_path):
    hashes = {}
    with subprocess.Popen(
        ["zstd", "--decompress", "--stdout", "--quiet", str(zstd_path)], stdout=subprocess.PIPE
    ) as decoder:
        with tarfile.open(fileobj=decoder.stdout, mode="r|") as tar:
            for member in tar:
                assert (
                    member.isfile()
                    and Path(member.name).name == member.name
                    and member.name not in hashes
                )
                hashes[member.name] = hashlib.file_digest(
                    tar.extractfile(member), "sha256"
                ).hexdigest()
        while decoder.stdout.read(1024 * 1024):
            pass
        assert decoder.wait() == 0
    return hashes


def inspect(region, artifact, original_zip, source_tar, previous_zip=None, streamed=None):
    run, head, source_head, modules, leaves, policies = RUNS[region]
    assert artifact["size_in_bytes"] == original_zip.stat().st_size
    original_digest = hash_file(original_zip) if streamed is None else streamed["zip_sha256"]
    assert "sha256:" + original_digest == artifact["digest"]
    assert artifact["workflow_run"]["id"] == run and artifact["workflow_run"]["head_sha"] == head
    assert artifact["workflow_run"]["head_branch"] == "research/math-fleet/w113"
    assert (
        artifact["workflow_run"]["repository_id"]
        == artifact["workflow_run"]["head_repository_id"]
        == 1481102258
    )
    expected_name = (
        "w113-C04-regional-objects-" + source_head
        if region == 4
        else "w113-kernel-verdict-" + source_head
    )
    assert artifact["name"] == expected_name
    manifest, names = sources(source_tar, region)
    with zipfile.ZipFile(original_zip) as archive:
        by_name = {Path(i.filename).name: i for i in archive.infolist() if not i.is_dir()}
        assert len(by_name) == sum(not i.is_dir() for i in archive.infolist())

        def get(base):
            return archive.read(by_name[base])

        key = f"W113Vega13-C{region:02d}-olean"
        meta_bytes = get(key + ".json")
        meta = json.loads(meta_bytes)
        borrowed = None
        if region == 4:
            assert (
                previous_zip
                and hash_file(previous_zip)
                == "90fc280060a4c817f07f85f344c67425a6726340b4d70e714ff1954108ef8305"
            )
            prior = json.loads(get("export-origin.json"))
            assert prior["run_id"] == 47496871673 and prior["source_commit"] == source_head
            borrowed = zipfile.ZipFile(previous_zip)
            original = borrowed
            verdict_bytes = original.read("receipts/verdict.json")
            assert prior["previous_verdict"] == json.loads(verdict_bytes)
            export = prior["export"]
        else:
            original = archive
            verdict_bytes = get("verdict.json")
            export = json.loads(verdict_bytes)["regional_olean_export"]
        try:
            verdict = json.loads(verdict_bytes)
            assert (
                verdict["verified"] is True
                and verdict["target"] == f"W113Vega13.C{region:02d}.solved"
            )
            assert verdict["type"] == f"W113Vega13.ChildRouter.SolvesCell {region}"
            assert verdict["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
            assert verdict["runtime"]["github_sha"] == source_head
            assert (verdict["leaves"], verdict["policies"], verdict["independent_modules"]) == (
                leaves,
                policies,
                modules,
            )
            assert verdict["archive"] == meta["source_archive_sha256"] == ARCHIVES[region]
            assert verdict["source"] == meta["source_sha256"] == manifest["original_sha256"]
            assert meta["theorem"] == verdict["target"] and meta["github_sha"] == source_head
            assert meta["module_sources"] == names and len(names) == modules + 3
            assert export == {
                "name": key + ".tar.zst",
                "bytes": meta["bytes"],
                "sha256": meta["sha256"],
                "modules": modules + 3,
            }
            by_module = {}
            for name, expected in names.items():
                receipt = json.loads(original.read(f"receipts/{name}.json"))
                assert receipt["exit"] == 0 and receipt["source_sha256"] == expected
                assert name + ".olean" in receipt["outputs"]
                assert not by_module.keys() & receipt["outputs"].keys()
                by_module.update(receipt["outputs"])
            assert meta["file_sha256"] == by_module
        finally:
            if borrowed:
                borrowed.close()
        if streamed is not None:
            assert (streamed["object_archive_bytes"], streamed["object_archive_sha256"]) == (meta["bytes"], meta["sha256"])
            assert streamed["file_sha256"] == by_module
        else:
            with tempfile.TemporaryDirectory(prefix="w113-regional-") as temp:
                zstd = Path(temp) / "regional.tar.zst"
                with archive.open(by_name[key + ".tar.zst"]) as source, zstd.open("wb") as destination:
                    count, hashed = copy_hash(source, destination)
                assert (count, hashed) == (meta["bytes"], meta["sha256"])
                assert tar_object_hashes(zstd) == by_module
    return {
        "run": run,
        "worker_commit": head,
        "original_kernel_commit": source_head,
        "artifact": {k: artifact[k] for k in ("id", "name", "size_in_bytes", "digest")},
        "regional_export": export,
        "verified_olean_files": len(by_module),
        "checked_module_source_digests": len(names),
        "source_archive_sha256": ARCHIVES[region],
        "original_native_verdict_sha256": DIGEST(verdict_bytes),
        "object_metadata_sha256": DIGEST(meta_bytes),
        "verified_native_theorem": verdict,
        "object_sha256": by_module,
        "module_sources": names,
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("region", type=int, choices=RUNS)
    ap.add_argument("artifact", type=Path)
    ap.add_argument("source_archive", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--previous-zip", type=Path)
    ap.add_argument("--local-zip", type=Path)
    args = ap.parse_args()
    metadata = json.loads(args.artifact.read_bytes())
    with tempfile.TemporaryDirectory(prefix="w113-regional-zip-") as temp:
        source = args.local_zip or Path(temp) / "original.zip"
        if not args.local_zip:
            download_exact(metadata, source)
        report = inspect(args.region, metadata, source, args.source_archive, args.previous_zip)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: report[k] for k in ("run", "verified_olean_files", "regional_export")}))
