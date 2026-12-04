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

    text = source.decode("utf-8")
    if "\x00" in text:
        raise ValueError("NUL byte in research source")

    banned = [
        r"\bsorry\b", r"\badmit\b", r"\bsorryAx\b", r"\baxioms?\b",
        r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
        r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b",
        r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
        r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b",
        r"\binitialize\b", r"\bbuiltin_initialize\b",
        r"\brun_\w*", r"\bby_elab\b", r"\battribute\b",
        r"\bdeclare_\w+", r"\bmeta\b", r"\bIO\b", r"\b(Base|E)IO\b",
        r"\bd?simproc\w*", r"\bregister_\w+", r"\baddDecl\w*",
        r"\bwithOptions\b", r"\bskipKernel\w*", r"\bdebug\.",
        r"\bunsafe\w*IO\b", r"MessageData",
        r"\b(MonadLog|logMessage|CommandElabM|CoreM|TermElabM|MetaM|TacticM)\b",
        r"\bdbg\w*", r"\b(reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)\b",
        r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)",
        r"\bdecide\s*:=\s*true", r"\bimport\s+Lean\b",
        r"#\w+",
    ]
    for pattern in banned:
        match = re.search(pattern, text)
        if match:
            raise ValueError(f"forbidden research-source token: {match.group(0)!r}")

    imports = re.findall(r"(?m)^\s*import\s+([^\n]+)", text)
    if not imports or imports[0].strip() != "FormalConjectures.ErdosProblems.«661»":
        raise ValueError("first import must be the pinned Erdos661 module")
    for module in imports[1:]:
        if not re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)*", module.strip()):
            raise ValueError("only Mathlib imports may follow Erdos661")

    for match in re.finditer(
        r"\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?", text
    ):
        name, value, local = match.group(2) or "", match.group(3) or "", match.group(4)
        if (
            name not in (
                "maxHeartbeats", "maxRecDepth",
                "synthInstance.maxHeartbeats", "synthInstance.maxSize"
            )
            or not value.isdigit()
            or not local
        ):
            raise ValueError("only numeric, local resource-limit options are allowed")

    appendix = bytearray(b"\n")
    line = source.count(b"\n") + 2
    report_lines = {}
    for name in manifest["declarations"]:
        appendix.extend(
            f"#check _root_.{name}\n#print axioms _root_.{name}\n".encode("ascii")
        )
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
