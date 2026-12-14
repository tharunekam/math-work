"""Install genuine Init artifacts and shared libraries from the exact Lean release."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import tarfile
import urllib.request

URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
SIZE = 570405234
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BINARIES = {
    "bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(4 * 1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    args = parser.parse_args()
    root, evidence = args.destination.resolve(), args.evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    if root.exists():
        raise RuntimeError("Runtime destination is not fresh")
    archive = root.parent / "row669-lean.tar.zst"
    if archive.exists():
        raise RuntimeError("Archive destination is not fresh")
    result = {"status": "failed", "url": URL, "expected_sha256": SHA256,
              "expected_bytes": SIZE, "started_utc": datetime.now(timezone.utc).isoformat(),
              "proof_executed": False}
    unpack = None
    try:
        root.parent.mkdir(parents=True, exist_ok=True)
        h = hashlib.sha256()
        size = 0
        with urllib.request.urlopen(URL, timeout=60) as source, archive.open("xb") as out:
            for block in iter(lambda: source.read(4 * 1024 * 1024), b""):
                out.write(block)
                h.update(block)
                size += len(block)
        result.update(archive_bytes=size, archive_sha256=h.hexdigest())
        if size != SIZE or h.hexdigest() != SHA256:
            raise RuntimeError("Pinned release archive differs")
        root.mkdir()
        unpack = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
        selected = 0
        with tarfile.open(fileobj=unpack.stdout, mode="r|") as stream:
            for member in stream:
                prefix = "lean-4.33.1-linux/"
                if not member.name.startswith(prefix):
                    continue
                name = member.name[len(prefix):]
                take = (name in BINARIES or name.startswith("lib/lean/Init/")
                        or name.startswith("lib/lean/Init.")
                        or (name.startswith("lib/") and ".so" in name))
                if not take:
                    continue
                if PurePosixPath(name).is_absolute() or ".." in PurePosixPath(name).parts:
                    raise RuntimeError("Unexpected archive path")
                member.name = name
                if member.islnk():
                    if not member.linkname.startswith(prefix):
                        raise RuntimeError("Unexpected hard-link target")
                    member.linkname = member.linkname[len(prefix):]
                stream.extract(member, path=root, filter="data")
                selected += 1
        unpack.stdout.close()
        if unpack.wait(timeout=30) != 0:
            raise RuntimeError("Release decompression failed")
        for name, expected in BINARIES.items():
            if digest(root / name) != expected:
                raise RuntimeError("Compiler/checker binary mismatch")
        files = []
        for path in sorted(root.rglob("*")):
            rel = path.relative_to(root).as_posix()
            if path.is_symlink():
                if not path.resolve().is_relative_to(root):
                    raise RuntimeError("Runtime symlink escapes root")
                files.append({"path": rel, "kind": "symlink", "target": os.readlink(path)})
            elif path.is_file():
                files.append({"path": rel, "kind": "file", "bytes": path.stat().st_size,
                              "sha256": digest(path)})
        manifest = {"schema_version": 1, "toolchain": "leanprover/lean4:v4.33.1",
                    "compiler_commit": COMMIT, "release_sha256": SHA256,
                    "release_url": URL, "files": files}
        save(root / "runtime-manifest.json", manifest)
        save(evidence / "runtime-manifest.json", manifest)
        (root / "archive.sha256").write_text(SHA256 + "\n", encoding="utf-8")
        result.update(status="passed", archive_authenticated=True, selected_members=selected,
                      runtime_manifest_sha256=digest(root / "runtime-manifest.json"),
                      runtime_files_and_symlinks=len(files))
        archive.unlink()
    except BaseException as exc:
        result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
        raise
    finally:
        if unpack is not None and unpack.poll() is None:
            unpack.kill()
            unpack.wait(timeout=30)
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save(evidence / "runtime-install.json", result)
        print(json.dumps(result), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
