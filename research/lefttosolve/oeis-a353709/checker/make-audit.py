#!/usr/bin/env python3
"""Append named Lean research audits to a byte-exact verified source."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_manifest(path):
    manifest = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
    if not isinstance(manifest, dict):
        raise ValueError("manifest must be a JSON object")
    digest = manifest.get("source_sha256")
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise ValueError("manifest needs a lowercase SHA-256 source digest")
    names = manifest.get("declarations")
    if not isinstance(names, list) or not names:
        raise ValueError("manifest needs a nonempty declaration list")
    component = r"[A-Za-z_][A-Za-z0-9_']*"
    qualified = re.compile(rf"{component}(?:\.{component})+")
    for name in names:
        if not isinstance(name, str) or not qualified.fullmatch(name):
            raise ValueError(f"invalid qualified declaration name {name!r}")
    if len(set(names)) != len(names):
        raise ValueError("duplicate declaration name")
    return manifest


def build_audit(source, manifest):
    if hashlib.sha256(source).hexdigest() != manifest["source_sha256"]:
        raise ValueError("source bytes do not match manifest SHA-256")
    appendix = bytearray(b"\n")
    line = source.count(b"\n") + 2
    report_lines = {}
    for name in manifest["declarations"]:
        appendix.extend(f"#check {name}\n#print axioms {name}\n".encode("ascii"))
        report_lines[name] = line + 1
        line += 2
    return source + appendix, report_lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("source", "manifest", "output"):
        parser.add_argument(argument, type=Path)
    args = parser.parse_args()
    if args.output.exists() and any(args.output.samefile(p) for p in (args.source, args.manifest)):
        parser.error("output must be separate from source and manifest")
    try:
        audit, _ = build_audit(args.source.read_bytes(), read_manifest(args.manifest))
        args.output.write_bytes(audit)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
