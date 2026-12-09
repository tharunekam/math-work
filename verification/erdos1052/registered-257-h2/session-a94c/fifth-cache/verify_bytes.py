"""Stream the split archive and compare each original Lake output with a built project."""
import hashlib
import json
from pathlib import Path
from subprocess import PIPE, Popen
import sys
import tarfile


def main():
    formal = Path(sys.argv[1]).resolve()
    packet = Path(__file__).resolve().parent
    meta = json.loads((packet / "cache-manifest.json").read_bytes())["modules"][0]
    prefix, stem = meta["module"].split(".")
    if prefix != "OMAReductions" or not stem.replace("_", "").isalnum():
        raise ValueError("Invalid registered module")
    lib = ".lake/build/lib/lean/OMAReductions/" + stem
    ir = ".lake/build/ir/OMAReductions/" + stem
    expected = {lib + ext for ext in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")}
    expected.update(ir + ext for ext in (".c", ".c.hash"))
    if set(meta["contents"]) != expected or meta["archive"] != stem + ".tar.zst":
        raise ValueError("Unexpected archive membership")
    parts = []
    compressed = hashlib.sha256()
    total = 0
    for i, part in enumerate(meta["parts"], 1):
        if part["name"] != f"{meta['archive']}.part-{i:03d}":
            raise ValueError("Invalid part name or order")
        path = packet / part["name"]
        data = path.read_bytes()
        if len(data) != part["bytes"] or hashlib.sha256(data).hexdigest() != part["sha256"]:
            raise ValueError(f"Part differs: {path.name}")
        compressed.update(data)
        total += len(data)
        parts.append(str(path))
    if compressed.hexdigest() != meta["archive_sha256"] or total != meta["archive_bytes"]:
        raise ValueError("Reassembled compressed archive differs")
    verified = {}
    with Popen(["cat", "--", *parts], stdout=PIPE) as joined:
        with Popen(["zstd", "-q", "-dc"], stdin=joined.stdout, stdout=PIPE) as decoder:
            joined.stdout.close()
            try:
                with tarfile.open(fileobj=decoder.stdout, mode="r|") as tar:
                    for member in tar:
                        path = member.name
                        if not member.isreg() or path not in expected or path in verified:
                            raise ValueError(f"Unexpected member: {path}")
                        origin = formal / path
                        if origin.is_symlink() or origin.stat().st_size != member.size:
                            raise ValueError(f"Original is missing or has different size: {path}")
                        digest = hashlib.sha256()
                        count = 0
                        with origin.open("rb") as live, tar.extractfile(member) as saved:
                            while block := saved.read(256 * 1024):
                                if block != live.read(len(block)):
                                    raise ValueError(f"Content differs: {path}")
                                digest.update(block)
                                count += len(block)
                            if live.read(1):
                                raise ValueError(f"Trailing original data: {path}")
                        if count != member.size or digest.hexdigest() != meta["contents"][path]:
                            raise ValueError(f"Size or digest differs: {path}")
                        verified[path] = {"bytes": count, "sha256": digest.hexdigest()}
                while decoder.stdout.read(256 * 1024):
                    pass
            finally:
                decoder.stdout.close()
            if decoder.wait():
                raise ValueError("zstd decoder failed")
        if joined.wait():
            raise ValueError("Part concatenation failed")
    if set(verified) != expected:
        raise ValueError("Missing original output")
    print(json.dumps({"module": meta["module"], "archive_sha256": compressed.hexdigest(),
                      "archive_bytes": total, "parts_verified": len(parts), "byte_identical": verified,
                      "verified_uncompressed_bytes": sum(i["bytes"] for i in verified.values()),
                      "wrote_project_files": False}, indent=2))


if __name__ == "__main__":
    main()
