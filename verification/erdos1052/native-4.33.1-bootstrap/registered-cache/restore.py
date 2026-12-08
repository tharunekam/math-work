#!/usr/bin/env python3
"""Restore exact registered Lake artifacts into a pinned, private formal-conjectures working copy."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE / "cache-manifest.json").read_text())
MODULES = MANIFEST["modules"]
CONFIG_SHA = "94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c"


def sha(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def unpack(info, tmp):
    archive = HERE / info["archive"]
    if not archive.is_file() and info.get("parts"):
        archive = tmp / archive.name
        with archive.open("xb") as assembled:
            for index, part in enumerate(info["parts"], start=1):
                name = f"{archive.name}.part-{index:03d}"
                if part["name"] != name:
                    raise ValueError(f"Unexpected archive part name: {part['name']}")
                source = HERE / name
                if source.stat().st_size != part["bytes"] or sha(source) != part["sha256"]:
                    raise ValueError(f"Archive part digest mismatch: {name}")
                with source.open("rb") as piece:
                    shutil.copyfileobj(piece, assembled)
    if sha(archive) != info["archive_sha256"] or archive.stat().st_size != info["archive_bytes"]:
        raise ValueError(f"Archive digest mismatch: {archive.name}")
    # The public manifest supplies the complete allowlist for each archive.
    prefix, module = info["module"].split(".")
    if prefix != "OMAReductions" or not module.replace("_", "").isalnum():
        raise ValueError(info["module"])
    expected = set(info["contents"])
    for name in expected:
        path = Path(name)
        if (str(path.parent) not in {".lake/build/lib/lean/OMAReductions", ".lake/build/ir/OMAReductions"}
                or not path.name.startswith(module + ".")):
            raise ValueError(name)
    seen = set()
    with archive.open("rb") as compressed, subprocess.Popen(
        ["zstd", "-qdc"], stdin=compressed, stdout=subprocess.PIPE
    ) as zstd:
        with tarfile.open(fileobj=zstd.stdout, mode="r|") as tar:
            for item in tar:
                if item.name not in expected - seen or not item.isfile():
                    raise ValueError(f"Unexpected archive member: {item.name}")
                path = tmp / item.name
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as out, tar.extractfile(item) as src:
                    shutil.copyfileobj(src, out)
                if sha(path) != info["contents"][item.name]:
                    raise ValueError(f"Wrong bytes: {item.name}")
                seen.add(item.name)
        zstd.stdout.close()
        if zstd.wait() != 0 or seen != expected:
            raise ValueError(f"Incomplete archive: {archive.name}")


def library_config(formal):
    lakefile = formal / "lakefile.toml"
    base = git(formal, "show", "HEAD:lakefile.toml")
    config = base
    for lib in ("OMAReductions", "OMAStatements"):
        config += (f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n'
                   'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n').encode()
    if hashlib.sha256(config).hexdigest() != CONFIG_SHA:
        raise ValueError("Pinned upstream checker library configuration differs")
    if lakefile.read_bytes() not in (base, config):
        raise ValueError("Use a fresh private formal-conjectures project with its pinned lakefile")
    return config


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path, help="Pinned private formal-conjectures build")
    parser.add_argument("checker", type=Path, help="Git checkout of the original upstream registered reductions")
    parser.add_argument("--replay", metavar="MODULE", help="Regenerate this module from source in a fresh project")
    parser.add_argument("--verify-archives-only", action="store_true", help="Verify all pins and archive contents without installing")
    args = parser.parse_args()
    formal, checker = args.formal.resolve(), args.checker.resolve()
    if args.replay and args.replay not in {x["module"] for x in MODULES}:
        raise ValueError("Unknown replay module")
    if subprocess.check_output(["lean", "--version"], text=True).strip() != MANIFEST["lean_version"]:
        raise ValueError("Use the exact Linux Lean release in the manifest")
    repos = [(formal, MANIFEST["formal_conjectures"])]
    repos += [(formal / ".lake/packages" / n, c) for n,c in MANIFEST["package_revisions"].items()]
    for repo, rev in repos:
        if git(repo, "rev-parse", "HEAD").decode().strip() != rev:
            raise ValueError(f"Unpinned project: {repo}")
        subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    config = library_config(formal)
    with tempfile.TemporaryDirectory(dir=formal) as td:
        tmp = Path(td)
        outputs = []
        sources = []
        for info in MODULES:
            blob = git(checker, "rev-parse", "HEAD:" + info["upstream_source"]).decode().strip()
            if blob != info["upstream_blob"]:
                raise ValueError("Canonical source changed: " + info["upstream_source"])
            data = git(checker, "cat-file", "blob", blob)
            if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != blob:
                raise ValueError("Incorrect source payload")
            module = info["module"]
            dst = formal / (module.replace(".", "/") + ".lean")
            if dst.exists() and dst.read_bytes() != data:
                raise ValueError("Conflicting local source: " + str(dst))
            sources.append((dst, data))
            unpack(info, tmp)
            if module == args.replay:
                olean = formal / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
                if olean.exists() and not args.verify_archives_only:
                    raise ValueError("An independent replay needs a directory without the target OLean")
            elif not args.verify_archives_only:
                for name, digest in info["contents"].items():
                    dst = formal / name
                    if dst.exists() and sha(dst) != digest:
                        raise ValueError("Conflicting artifact: " + str(dst))
                    outputs.append((tmp/name, dst))
        if args.verify_archives_only:
            print(f"Verified the sources, pins, traces and contents of {len(MODULES)} archives")
            return
        (formal / "lakefile.toml").write_bytes(config)
        for lib in ["OMAReductions","OMAStatements"]:
            (formal / lib).mkdir(exist_ok=True)
        for dst,data in sources:
            if not dst.exists():
                with dst.open("xb") as stream: stream.write(data)
        for src,dst in outputs:
            dst.parent.mkdir(parents=True, exist_ok=True)
            if not dst.exists(): os.link(src,dst)
    if args.replay:
        subprocess.run(["lake","build","+"+args.replay+":olean"],cwd=formal,check=True)
    subprocess.run(["lake","build","--no-build",*["+"+i["module"]+":olean" for i in MODULES]],
                   cwd=formal,check=True)
    print(f"Lake verified {len(MODULES)} completed registered modules")


if __name__ == "__main__":
    main()
