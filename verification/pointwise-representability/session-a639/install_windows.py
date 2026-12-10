"""Install the exact official Lean4.33.1 Windows ZIP after full SHA256 validation."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import time
import traceback
import urllib.error
import urllib.request
import zipfile

ASSET_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-windows.zip"
ASSET_NAME = "lean-4.33.1-windows.zip"
ASSET_ID = 523687460
ASSET_BYTES = 842456015
ASSET_SHA256 = "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d"

def digest_file(path):
    result = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    destination, results = args.destination.resolve(), args.results.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    archive = destination / ASSET_NAME
    receipt = {
        "kind": "official_lean_release_install",
        "session": "sess-20261210-0037-a639",
        "state": "incomplete",
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "asset_url": ASSET_URL, "asset_name": ASSET_NAME, "asset_id": ASSET_ID,
        "expected_bytes": ASSET_BYTES, "expected_sha256": ASSET_SHA256,
        "sha256_verified_before_extraction": False,
        "executed_before_verification": False,
        "installer_sha256": digest_file(Path(__file__)),
    }
    (results / "install.stdout").write_bytes(b"")
    (results / "install.stderr").write_bytes(b"")

    def checkpoint():
        (results / "install-receipt.json").write_bytes(
            (json.dumps(receipt, indent=2) + "\n").encode("utf-8"))

    def log(message):
        print(message, flush=True)
        with (results / "install.stdout").open("a", encoding="utf-8", newline="\n") as out:
            out.write(message + "\n")

    checkpoint()
    try:
        if os.name != "nt":
            raise RuntimeError("This installer is only for the official Windows release")
        for attempt in range(1, 4):
            receipt["download_attempt"] = attempt
            checkpoint()
            try:
                request = urllib.request.Request(ASSET_URL, headers={"User-Agent": "sun-a639-exact-lean"})
                digest = hashlib.sha256()
                size = 0
                with urllib.request.urlopen(request, timeout=120) as response, archive.open("wb") as target:
                    for block in iter(lambda: response.read(1024 * 1024), b""):
                        target.write(block)
                        digest.update(block)
                        size += len(block)
                receipt["downloaded_bytes"] = size
                receipt["actual_sha256"] = digest.hexdigest()
                if size != ASSET_BYTES or digest.hexdigest() != ASSET_SHA256:
                    raise ValueError("Official release archive size or SHA256 did not match")
                break
            except (urllib.error.URLError, TimeoutError, ConnectionError):
                if attempt == 3:
                    raise
                log("Transient download failure; retrying the same pinned official asset")
                time.sleep(5)
        receipt["sha256_verified_before_extraction"] = True
        checkpoint()
        log("Official Windows release SHA256 verified: " + ASSET_SHA256)
        with zipfile.ZipFile(archive) as package:
            for item in package.infolist():
                relative = PurePosixPath(item.filename)
                if relative.is_absolute() or ".." in relative.parts:
                    raise ValueError("Unexpected nonrelative archive member")
            package.extractall(destination)
        candidates = list(destination.glob("*/bin/lean.exe"))
        if len(candidates) != 1:
            raise ValueError("Expected one official Lean installation in the archive")
        lean_root = candidates[0].parent.parent
        leanchecker = lean_root / "bin" / "leanchecker.exe"
        if not leanchecker.is_file():
            raise ValueError("Official release is missing leanchecker.exe")
        receipt["lean_root"] = str(lean_root)
        receipt["lean_binary_sha256"] = digest_file(candidates[0])
        receipt["leanchecker_binary_sha256"] = digest_file(leanchecker)
        with open(os.environ["GITHUB_ENV"], "a", encoding="utf-8", newline="\n") as environment:
            environment.write("SUN_LEAN_ROOT=" + str(lean_root) + "\n")
        archive.unlink()
        receipt["state"] = "installed"
        log("Installed authenticated lean.exe and leanchecker.exe; compilation is a separate step")
    except Exception as error:
        receipt["state"] = "failed"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (results / "install.stderr").write_bytes(traceback.format_exc().encode("utf-8"))
        raise
    finally:
        receipt["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        checkpoint()

if __name__ == "__main__":
    main()
