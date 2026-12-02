#!/usr/bin/env python3
"""Read immutable source Git objects and restore exact original archive files."""
import hashlib
import json
import pathlib
import subprocess
import tempfile

PIN = "af37edf38d1993992f8352f564ee260939e8edfd"
REMOTE = "https://github.com/tharunekam/open-math-agents.git"
SOURCE = "research/gaussian-fermat-catalan-identity"
OUT = pathlib.Path(__file__).resolve().parent / "archive"
EXPECTED = {
    "GaussianFermatCatalan.lean": "38defdbae8318d0bad519ff3ded6396c824862ebbc3d5c49aa199fa3ade69947",
    "GaussianFermatCatalanMathlib.lean": "63cc9bf5563056039bc848c58f4f8e044bf08d3166cd61b46f2de4dcf3a15076",
}

def main():
    with tempfile.TemporaryDirectory(prefix="gaussian-fc-") as tmp:
        def git(*args):
            return subprocess.check_output(["git", "-C", tmp, *args])
        git("init", "-q")
        git("remote", "add", "origin", REMOTE)
        git("config", "remote.origin.promisor", "true")
        git("config", "remote.origin.partialclonefilter", "blob:none")
        git("fetch", "--no-tags", "--depth=2", "--filter=blob:none", "origin", PIN)
        assert git("rev-parse", "FETCH_HEAD").decode().strip() == PIN
        changes = git("diff-tree", "--no-commit-id", "-r", "--name-status", PIN).decode().splitlines()
        assert len(changes) == 14 and all(x.startswith("A\t" + SOURCE + "/") for x in changes), changes
        entries = git("ls-tree", "-r", "-z", PIN, "--", SOURCE).split(b"\0")
        files = {}
        for entry in entries:
            if not entry:
                continue
            header, path = entry.split(b"\t", 1)
            mode, typ, sha = header.decode().split()
            assert typ == "blob" and mode in {"100644", "100755"}, header
            relative = pathlib.PurePosixPath(path.decode()).relative_to(SOURCE)
            assert relative.parts and ".." not in relative.parts
            data = git("cat-file", "blob", sha)
            assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == sha
            digest = hashlib.sha256(data).hexdigest()
            name = relative.as_posix()
            if name in EXPECTED:
                assert digest == EXPECTED[name], (name, digest)
            files[name] = (data, sha, digest, mode)
        assert len(files) == 14 and set(EXPECTED) <= set(files)
        assert {x[2:] for x in changes} == {SOURCE + "/" + x for x in files}
        for name, (data, _, _, _) in files.items():
            target = OUT / name
            assert not target.is_symlink() and not any(p.is_symlink() for p in target.parents if p == OUT or OUT in p.parents)
            if target.exists():
                assert target.read_bytes() == data, f"Refusing to overwrite mismatching {target}"
        assert (OUT.parent / "proof" / "GaussianFermatCatalanMathlib.lean").read_bytes() == files["GaussianFermatCatalanMathlib.lean"][0]
        for name, (data, _, _, mode) in files.items():
            target = OUT / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            target.chmod(0o755 if mode == "100755" else 0o644)
        manifest = {"source_commit": PIN, "source_directory": SOURCE, "file_count": len(files),
                    "files": {name: {"bytes": len(data), "git_blob_sha1": sha, "sha256": digest, "mode": mode}
                              for name, (data, sha, digest, mode) in sorted(files.items())}}
        (OUT.parent / "archive-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        print(f"Verified and restored {len(files)} original files to {OUT}")

if __name__ == "__main__":
    main()
