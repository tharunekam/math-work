"""Record recoverable objects when the runner cannot advance the worker ref."""
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile

from compress_catalogue import BRANCH, PREFIX, persist


def compact_range(archive, receipt, output):
    """Keep original sources and checker output in Git, with compiled objects in the Actions archive."""
    result = json.loads(receipt.read_bytes())
    assert result["exit_status"] == 0 and result["index"] in range(24)
    label = f"kernel22-part-{result['index']:02}"
    assert archive.name == label + ".tar.gz" and receipt.name == label + ".json"
    capsule = output / (label + "-sources.tar.gz")
    included = set()
    objects = {}
    with archive.open("rb") as raw, tarfile.open(fileobj=raw, mode="r|gz") as original:
        with capsule.open("wb") as dest, gzip.GzipFile(filename="", fileobj=dest, mode="wb",
                                                       mtime=0, compresslevel=3) as zipped:
            with tarfile.open(fileobj=zipped, mode="w|") as sources:
                for item in original:
                    assert item.isfile() and Path(item.name).name == item.name
                    assert item.name not in included
                    included.add(item.name)
                    stream = original.extractfile(item)
                    if item.name.endswith(".olean"):
                        objects[item.name] = hashlib.file_digest(stream, "sha256").hexdigest()
                    elif item.name.endswith(".lean") or item.name == receipt.name:
                        data = stream.read()
                        if item.name.endswith(".lean"):
                            assert hashlib.sha256(data).hexdigest() == result["files"][item.name]
                        else:
                            assert data == receipt.read_bytes()
                        sources.addfile(item, io.BytesIO(data))
                    else:
                        sources.addfile(item,stream)
    assert objects == {n:h for n,h in result["files"].items() if n.endswith(".olean")}
    assert set(result["files"]) <= included and receipt.name in included
    assert result["root"] + ".lean" in included and result["root"] + ".olean" in objects
    paths = []
    chunks = []
    with capsule.open("rb") as stream:
        while data := stream.read(4*1024*1024):
            piece = output / (capsule.name + f".{len(paths):03}")
            piece.write_bytes(data)
            paths.append(piece)
            chunks.append(dict(name=piece.name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest()))
    assert paths
    def identity(path):
        with path.open("rb") as stream:
            return dict(name=path.name,bytes=path.stat().st_size,
                        sha256=hashlib.file_digest(stream,"sha256").hexdigest())
    manifest = output / ("publication-" + label + "-sources.json")
    manifest.write_text(json.dumps(dict(source=identity(capsule), chunks=chunks, complete_archive=identity(archive),
                                        original_receipt=identity(receipt), producer=result["worker"],
                                        publication_run=os.environ["GITHUB_RUN_ID"],
                                        publication_worker=os.environ["GITHUB_SHA"]),indent=2)+"\n")
    return [*paths, receipt, manifest]


def publish_verified(paths, message, output):
    if len(paths) == 2 and paths[0].name.startswith("kernel22-part-") and paths[0].name.endswith(".tar.gz"):
        paths = compact_range(paths[0], paths[1], Path(output))
    try:
        return persist(paths, message)
    except RuntimeError as error:
        # Only the specific rejected ref update follows this path. All other
        # failures, including an unavailable object or an invalid proof, propagate.
        if str(error).strip() != "gh: Resource not accessible by integration (HTTP 403)":
            raise
    files = []
    repository = os.environ["GITHUB_REPOSITORY"]
    for path in paths:
        size = path.stat().st_size
        blob = hashlib.sha1(f"blob {size}\0".encode())
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while chunk := stream.read(1024 * 1024):
                blob.update(chunk)
                digest.update(chunk)
        subprocess.run(["gh", "api", "--method", "HEAD", "--silent",
                        f"repos/{repository}/git/blobs/{blob.hexdigest()}"], check=True)
        files.append({"path": PREFIX + "/" + path.name, "blob": blob.hexdigest(),
                      "bytes": size, "sha256": digest.hexdigest()})
    pending = {
        "status": "VERIFIED_ARTIFACT_PENDING_REF_UPDATE", "repository": repository,
        "branch": BRANCH, "run": os.environ["GITHUB_RUN_ID"],
        "source": os.environ["GITHUB_SHA"], "commit_message": message, "files": files,
    }
    receipt = Path(output) / ("publication-" + paths[0].name + ".json")
    receipt.write_text(json.dumps(pending, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(pending), flush=True)
    return None
