"""Authenticate two original source archives, then generate or replay a flat presentation."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
MASTER = "4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d"
COMMIT = "6b74b5e3c7c09f3e1ca641043cdd518eb33cb97a"
AUTH = "Owner36InheritedAuthenticator"
PROFILES = ("coarse", "fine")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def extract(path, sha, expected, dest):
    if digest(path.read_bytes()) != sha:
        raise ValueError(f"Original archive digest mismatch: {path}")
    with tarfile.open(path, "r:gz") as packet:
        for name, source_sha in expected.items():
            file = name + ".lean"
            members = [m for m in packet.getmembers() if m.name == file]
            if len(members) != 1 or not members[0].isfile():
                raise ValueError("Missing or ambiguous source: " + file)
            data = packet.extractfile(members[0]).read()
            if digest(data) != source_sha:
                raise ValueError("Original source digest mismatch: " + file)
            (dest / file).write_bytes(data)


def generate(cofactor, words, out, meta):
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("Use an empty output directory")
    originals = out / "original"
    originals.mkdir()
    core = {r["name"]: r["source_sha256"] for r in meta["core_modules"]}
    if len(core) != 6 or meta["source_commit"] != COMMIT:
        raise ValueError("Unexpected original input manifest")
    extract(cofactor, meta["cofactor_archive"]["sha256"], core, originals)
    extract(words, meta["word_archive"]["sha256"], {AUTH: MASTER}, originals)
    for profile in PROFILES:
        subprocess.run(["node", str(HERE / "generate.mjs"), str(originals / (AUTH + ".lean")), profile,
                        str(out / profile), str(HERE / (profile + "-plan.json"))], check=True)
    for name in ("original-coverage.json", "packed-words.json"):
        if (out / "coarse" / name).read_bytes() != (out / "fine" / name).read_bytes():
            raise ValueError("Profiles disagree on the original semantic inventory: " + name)


def replay(profile, out, meta):
    generated = out / ("fine" if profile == "fine-mask-prefix" else profile)
    plan = json.loads((generated / "split-plan.json").read_bytes())
    if plan != json.loads((HERE / (generated.name + "-plan.json")).read_bytes()):
        raise ValueError("Generated plan changed before replay")
    sources = generated / "sources"
    for name, expected in plan["generated_sha256"].items():
        if digest((sources / (name + ".lean")).read_bytes()) != expected:
            raise ValueError("Generated source changed before replay: " + name)
    for row in meta["core_modules"]:
        src = out / "original" / (row["name"] + ".lean")
        if digest(src.read_bytes()) != row["source_sha256"]:
            raise ValueError("Core source changed before replay: " + row["name"])
        shutil.copyfile(src, sources / src.name)
    modules = plan["module_order"]
    if profile == "fine-mask-prefix":
        modules = modules[:modules.index("Owner36AuditData") + 1] + ["Owner36AuditrowGoodBlock0", "Owner36AuditrowGoodBlock1"]
    modules = [r["name"] for r in meta["core_modules"]] + modules
    subprocess.run([sys.executable, "-I", str(HERE.parent / "bounded" / "replay_modules.py"),
                    str(sources), str(out / ("objects-" + profile)), *modules], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    gen = modes.add_parser("generate")
    gen.add_argument("cofactor_archive", type=Path)
    gen.add_argument("word_archive", type=Path)
    gen.add_argument("output", type=Path)
    native = modes.add_parser("replay")
    native.add_argument("profile", choices=(*PROFILES, "fine-mask-prefix"))
    native.add_argument("output", type=Path)
    args = parser.parse_args()
    meta = json.loads((HERE.parent / "verification.json").read_bytes())
    if args.mode == "generate":
        generate(args.cofactor_archive, args.word_archive, args.output.resolve(), meta)
    else:
        replay(args.profile, args.output.resolve(), meta)


if __name__ == "__main__":
    main()
