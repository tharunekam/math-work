"""Read the genuine C00 lane ZIPs, verify source/object pairs and retain compact receipts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import zipfile

from read_regional_objects import ARCHIVES, RUNS, copy_hash, download_exact, sources


def distribution(manifest):
    loads = [0] * 8
    groups = [[] for _ in loads]
    for name, info in sorted(manifest["modules"].items(), key=lambda p: (-p[1]["bytes"], p[0])):
        lane = min(range(len(loads)), key=loads.__getitem__)
        groups[lane].append(name)
        loads[lane] += info["bytes"]
    return groups


def unpack(original, lane):
    receipts = {}
    objects = {}
    sizes = {}
    with zipfile.ZipFile(original) as outer:
        item, = outer.infolist()
        assert item.filename == f"kernel-lane-{lane}.tar.zst" and not item.is_dir()
        with outer.open(item) as source, subprocess.Popen(
            ["zstd", "-dcq"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
        ) as decoder, ThreadPoolExecutor(1) as feeder:
            def transfer():
                with decoder.stdin as dest:
                    return copy_hash(source, dest)
            job = feeder.submit(transfer)
            try:
                with tarfile.open(fileobj=decoder.stdout, mode="r|") as archive:
                    for member in archive:
                        path = Path(member.name)
                        assert member.isfile() and len(path.parts) == 2
                        if path.parent == Path("receipts"):
                            assert path.suffix == ".json" and member.size < 200000 and path.stem not in receipts
                            receipts[path.stem] = json.load(archive.extractfile(member))
                        else:
                            assert path.parent == Path("formal") and path.name not in objects
                            objects[path.name] = hashlib.file_digest(archive.extractfile(member), "sha256").hexdigest()
                            sizes[path.name] = member.size
                while decoder.stdout.read(1024 * 1024):
                    pass
                assert decoder.wait() == 0
                archive_bytes, archive_sha = job.result()
                assert archive_bytes == item.file_size
            finally:
                if decoder.poll() is None:
                    decoder.kill()
                    decoder.wait()
    return receipts, objects, sizes, {"sha256": archive_sha, "bytes": archive_bytes}


def check(artifact, manifest, names, output):
    run, head, source_head, _, _, _ = RUNS[0]
    workflow = artifact["workflow_run"]
    assert workflow["id"] == run and workflow["head_sha"] == head
    assert workflow["repository_id"] == workflow["head_repository_id"] == 1481102258
    assert workflow["head_branch"] == "research/math-fleet/w113"
    pat = re.fullmatch(r"w113-kernel-lane-([0-7])", artifact["name"])
    assert pat and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"])
    lane = int(pat[1])
    expected = distribution(manifest)[lane]
    with tempfile.TemporaryDirectory(prefix="w113-native-leaf-") as tmp:
        original = Path(tmp) / "original.zip"
        download_exact(artifact, original, chunk_size=4 * 1024 * 1024)
        receipts, objects, sizes, archive = unpack(original, lane)
    descriptor = receipts.pop(f"lane{lane}")
    assert descriptor == {"github_sha":source_head, "lane":lane, "modules":expected}
    assert set(receipts) == set(expected)
    complete = {}
    leaves = set()
    for module in expected:
        proof = receipts[module]
        assert proof["module"] == module and proof["source_sha256"] == names[module]
        assert proof["exit"] == 0 and proof["seconds"] >= 0
        assert module + ".olean" in proof["outputs"] and not complete.keys() & proof["outputs"].keys()
        for filename, digest in proof["outputs"].items():
            assert filename.startswith(module + ".") and objects[filename] == digest
        complete.update(proof["outputs"])
        module_leaves = manifest["modules"][module]["leaves"]
        assert not leaves.intersection(module_leaves) and len(set(module_leaves)) == len(module_leaves)
        leaves.update(module_leaves)
    assert complete == objects
    evidence = {"run":run, "caller_commit":head, "proof_commit":source_head, "lane":lane,
        "source_archive_sha256":ARCHIVES[0], "source_monolith_sha256":manifest["original_sha256"],
        "artifact":{k:artifact[k] for k in ("id","name","size_in_bytes","digest")},
        "object_tar_zst":archive, "verified_leaf_modules":len(expected),
        "verified_object_files":len(complete), "uncompressed_object_bytes":sum(sizes.values()),
        "distinct_checked_endpoint_leaves":len(leaves), "endpoint_nodes":sorted(leaves),
        "module_receipts":receipts}
    dest = output / f"C00-native-lane{lane}-object-readback.json"
    dest.write_text(json.dumps(evidence,sort_keys=True,indent=2)+"\n")
    return (lane,len(expected),len(leaves),len(complete),artifact["id"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("artifacts","source_archive","output"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    metadata = json.loads(args.artifacts.read_bytes())
    assert metadata and len({a["name"] for a in metadata}) == len(metadata)
    manifest, source_sha = sources(args.source_archive,0)
    args.output.mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(min(2,len(metadata))) as pool:
        rows = list(pool.map(lambda a:check(a,manifest,source_sha,args.output), metadata))
    print(json.dumps({"original_lanes":sorted(rows)}))
