#!/usr/bin/env python3
"""Pinned, read-only helpers for the Outer61 initial synthetic staging run."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PINS_SHA256 = "12529b5dc3213c84bd9c32c7e283c8fdb70f4814308bd837c8f637b36c0741ab"

def require(value, message):
    if not value:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def read_json(path):
    return json.loads(Path(path).read_bytes())

def verify_bytes(data, pin, label):
    require(len(data) == pin["bytes"], label + " byte count mismatch")
    require(sha(data) == pin["sha256"], label + " SHA256 mismatch")
    require(git_blob(data) == pin["git_blob"], label + " Git blob mismatch")

def load_pins():
    raw = (HERE / "pins.json").read_bytes()
    require(sha(raw) == PINS_SHA256, "Frozen audit pins changed")
    pins = json.loads(raw)
    verify_bytes((HERE / "expected-manifest.json").read_bytes(), pins["manifest"], "Expected manifest")
    for filename, key in [("canonical-check.sh", "tools/check.sh"),
                          ("canonical-oma_guard.lean", "tools/oma_guard.lean")]:
        raw = (HERE / filename).read_bytes()
        require(sha(raw) == pins["trusted_inputs"][key]["sha256"], "Canonical helper SHA256 changed")
        require(git_blob(raw) == pins["trusted_inputs"][key]["git_blob"], "Canonical helper Git blob changed")
    return pins

def load_binding(path):
    binding = read_json(path)
    for key in ["run_id", "job_id", "run_attempt"]:
        require(type(binding.get(key)) is int and binding[key] > 0, "Missing/invalid binding: " + key)
    require(re.fullmatch(r"[0-9a-f]{40}", binding.get("worker_head", "")), "Missing/invalid worker head")
    return binding

def reconstruct_layout(source, guard_source, guard_command, nonce, theorem):
    """Reconstruct stock header insertion as text; never execute Lean or traces.

    The header scanner below mirrors pinned tools/check.sh lines 198--242.
    Counting uses newlines, exactly as wc -l and the checker do.
    """
    src = source.decode("utf-8", "surrogateescape")
    audit = re.sub(r"\Aimport Lean\n", "", guard_source.decode("utf-8"))
    i, end, n = 0, 0, len(src)
    module = re.compile(r"(?:«[^»]*»|[^\s«/-])+")
    imports = []
    while i < n:
        if src[i] in " \t\r\n":
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j + 1
        elif src.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                elif src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                else:
                    i += 1
            if depth:
                break
        elif re.match(r"import(?![\w.\x27!?«])", src[i:i + 7]) and src.startswith("import", i):
            i += 6
            while i < n:
                if src[i] in " \t\r\n":
                    i += 1
                elif src.startswith("--", i):
                    j = src.find("\n", i)
                    i = n if j < 0 else j + 1
                elif src.startswith("/-", i):
                    depth, i = 1, i + 2
                    while i < n and depth:
                        if src.startswith("-/", i):
                            depth, i = depth - 1, i + 2
                        elif src.startswith("/-", i):
                            depth, i = depth + 1, i + 2
                        else:
                            i += 1
                else:
                    break
            match = module.match(src, i)
            if not match:
                break
            imports.append(match.group())
            i = end = match.end()
        else:
            break
    inserted_after = src[:end].count("\n") + 1
    inserted_lines = audit.count("\n") + 2
    staged = src[:end] + "\n" + audit + "\n" + src[end:]
    staged += "\n%s\n#print \"%s\"\n#print axioms _root_.%s\n" % (guard_command, nonce, theorem)
    audit_line = staged.count("\n")
    return {
        "source_newlines": src.count("\n"),
        "source_splitlines": len(src.splitlines()),
        "imports": imports,
        "import_count": len(imports),
        "guard_insertion_after_line": inserted_after,
        "guard_inserted_lines": inserted_lines,
        "source_line_mapping_threshold": inserted_after + inserted_lines,
        "expected_generated_lines": {"guard": audit_line - 2, "nonce": audit_line - 1, "axioms": audit_line},
        "generated_bytes": len(staged.encode("utf-8", "surrogateescape")),
        "generated_sha256": sha(staged.encode("utf-8", "surrogateescape")),
        "generated_file_materialized": False,
        "note": "Text reconstruction only; actual acceptance remains the official stock verdict.",
    }

def verify_connector_file(record, pin, label):
    require(record.get("encoding", "utf-8") in ["utf-8", "utf8"], label + " unexpected encoding")
    require(record.get("sha") == pin["git_blob"], label + " connector Git blob mismatch")
    data = record["content"].encode("utf-8")
    verify_bytes(data, pin, label)
    return data
