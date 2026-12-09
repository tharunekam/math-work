"""Archive native Lean outputs with exact source and compiler identities."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile


def file_sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def git_head(path):
    if not (path / ".git").exists():
        return None
    return subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=path, text=True
    ).strip()


def main():
    parser = argparse.ArgumentParser()
    for name in ["results", "proof", "formal", "baseline"]:
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    files = []
    for name in ["base", "build"]:
        directory = results / name
        if directory.exists():
            files.extend(
                path for path in directory.rglob("*")
                if path.is_file() and not path.is_symlink()
            )
    files.sort(key=lambda path: path.relative_to(results).as_posix())
    version_path = results / "lean-version.txt"
    identities = {
        "proof_commit": git_head(args.proof.resolve()),
        "baseline_commit": git_head(args.baseline.resolve()),
        "formal_commit": git_head(args.formal.resolve()),
        "mathlib_commit": git_head(args.formal.resolve() / ".lake/packages/mathlib"),
        "lean_version": version_path.read_text().strip() if version_path.exists() else None,
    }
    entries = [
        {
            "path": path.relative_to(results).as_posix(),
            "bytes": path.stat().st_size,
            "sha256": file_sha256(path),
        }
        for path in files
    ]
    manifest = {
        "schema_version": 1,
        "kind": "native-build-checkpoint",
        "identities": identities,
        "files": entries,
        "file_count": len(entries),
        "bytes": sum(row["bytes"] for row in entries),
        "acceptance_receipts": ["checks/", "runner/public-receipts/"],
    }
    manifest_path = results / "native-checkpoint-manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    archive = results / "native-checkpoint.tar.zst"
    with archive.open("wb") as destination:
        compressor = subprocess.Popen(
            ["zstd", "-T0", "-3", "-c"],
            stdin=subprocess.PIPE,
            stdout=destination,
        )
        with tarfile.open(fileobj=compressor.stdin, mode="w|") as bundle:
            for path in files:
                bundle.add(
                    path,
                    arcname=path.relative_to(results).as_posix(),
                    recursive=False,
                )
            bundle.add(manifest_path, arcname=manifest_path.name, recursive=False)
        compressor.stdin.close()
        status = compressor.wait()
        if status != 0:
            raise RuntimeError(f"Checkpoint compression failed with exit {status}")
    archive_sha = file_sha256(archive)
    (results / "native-checkpoint-sha256.txt").write_text(
        f"{archive_sha}  {archive.name}\n", encoding="utf-8"
    )
    print(
        json.dumps({
            "identities": identities,
            "files": len(entries),
            "uncompressed_bytes": manifest["bytes"],
            "archive_bytes": archive.stat().st_size,
            "archive_sha256": archive_sha,
        }),
        flush=True,
    )


if __name__ == "__main__":
    main()
