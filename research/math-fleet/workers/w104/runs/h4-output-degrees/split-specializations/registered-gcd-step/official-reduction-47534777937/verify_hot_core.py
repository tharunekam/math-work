"""Reuse byte-identical hot Init/Std files with every required stock facet."""
import argparse
import hashlib
import json
import os
from pathlib import Path


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


def build(installed, cache, output):
    counts = {"hot": 0, "fallback": 0, "hot_bytes": 0, "fallback_bytes": 0}
    suffixes = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
    files = []
    for name in ("Init", "Std"):
        files.extend((installed / name).rglob("*"))
        files.extend(installed.glob(name + ".*"))
    for original in sorted(files):
        if not original.is_file() or not original.name.endswith(suffixes):
            continue
        relative = original.relative_to(installed)
        cached = cache / relative
        chosen, kind = original, "fallback"
        if cached.exists():
            if cached.stat().st_size != original.stat().st_size or digest(cached) != digest(original):
                raise RuntimeError("stock comparison failed for " + str(relative))
            chosen, kind = cached, "hot"
        link = output / relative
        link.parent.mkdir(parents=True, exist_ok=True)
        if link.is_symlink():
            if link.resolve() != chosen.resolve():
                raise RuntimeError("existing link differs at " + str(relative))
        else:
            link.symlink_to(chosen)
        counts[kind] += 1
        counts[kind + "_bytes"] += original.stat().st_size
    if counts["hot"] + counts["fallback"] != 5570:
        raise RuntimeError("incomplete stock v4.33.1 Init/Std inventory")
    temporary = output / "verified.json.tmp"
    temporary.write_text(json.dumps(counts, indent=2) + "\n")
    os.replace(temporary, output / "verified.json")
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("installed", type=Path, help="pinned installation lib/lean")
    parser.add_argument("cache", type=Path, help="candidate hot installation lib/lean")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.installed.resolve(), args.cache.resolve(), args.output.resolve())))
