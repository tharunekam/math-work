#!/usr/bin/env python3
"""Strict generic residual-theory checks; no literal row evaluation or stock claim."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SESSION = "sess-20261211-2242-f2f3"
LEAN_VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
NAMES = ["Item", "Cursor", "residual", "advance", "residual_singleton", "child_splice",
         "decode_succ", "advance_preserves_residual", "compose_segments", "decode_of_advance",
         "decode_of_segment_and_residual", "run_of_residual", "run_of_advance",
         "test_of_residual", "test_of_advance"]


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(value, message):
    if not value:
        raise RuntimeError(message)


def main():
    binary = Path(os.environ.get("H3_RESIDUAL_LEAN_BIN",
        str(ROOT.parent / "lean-runtime/lean-4.33.1-linux/bin")))
    env = dict(os.environ)
    env["PATH"] = str(binary) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [HERE / "deps", HERE, ROOT]))
    env["LEAN_NUM_THREADS"] = "1"
    logs = HERE / "logs"
    logs.mkdir(exist_ok=True)
    source = ROOT / "lemmas/H3ResidualF2f3/Composition.lean"
    sources = [source, HERE / "Signatures.lean", HERE / "Axioms.lean", HERE / "deps/PureNumericDefault.lean"]
    before = {str(p.relative_to(ROOT)): digest(p) for p in sources}
    require(before[str(sources[-1].relative_to(ROOT))] ==
        "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c", "exact inherited base source")
    require(digest(HERE / "deps/PureNumericDefault.olean") ==
        "17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9", "authenticated inherited base object")
    toolchain = json.loads((HERE / "inherited-evidence/toolchain.json").read_text())
    require(toolchain["verified_archive_sha256"] ==
        "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235", "authenticated compiler release")
    for name, expected in toolchain["binary_sha256"].items():
        require(digest(binary / name) == expected, "local executable matches authenticated release: " + name)
    receipt = {"session_id": SESSION, "status": "RUNNING", "stock_verdict": None,
               "whole_H3_proved": False, "literal_rows_evaluated": [],
               "scope": "generic exact residual composition over unchanged original decoder",
               "claim_commit": "44f475c8cdea705abec952221be4b1b1d87a4ad2",
               "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "source_sha256": before, "driver_sha256": digest(__file__),
               "dependency_receipt_sha256": digest(HERE / "dependency-receipt.json"),
               "LEAN_PATH": env["LEAN_PATH"], "commands": [], "axioms": {}}

    def save():
        (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(label, argv, cwd, empty=False, marker=None):
        start = time.monotonic()
        entry = {"label": label, "argv": argv, "cwd": str(cwd),
                 "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
        receipt["commands"].append(entry)
        save()
        try:
            proc = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=300)
            entry["exit_code"] = proc.returncode
            out, err = proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as exc:
            entry["exit_code"] = "TIMEOUT"
            out, err = exc.stdout or b"", exc.stderr or b""
        entry["seconds"] = round(time.monotonic() - start, 6)
        for stream, raw in (("stdout", out), ("stderr", err)):
            path = logs / (label + "." + stream)
            path.write_bytes(raw)
            entry[stream] = {"path": str(path.relative_to(HERE)), "bytes": len(raw), "sha256": digest(path)}
        save()
        print(label, entry["exit_code"], len(out), len(err), flush=True)
        require(entry["exit_code"] == 0, "command failed: " + label)
        if empty:
            require(not out and not err, "strict clean output: " + label)
        if marker is not None:
            require(out.decode() == marker and not err, "exact kernel replay output: " + label)
        return out.decode()

    try:
        version = run("lean-version", ["lean", "--version"], HERE)
        require(version.strip() == LEAN_VERSION, "compiler version")
        receipt["lean_version"] = version.strip()
        strict = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                  "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        run("kernel-base", ["leanchecker", "-v", "PureNumericDefault"], HERE,
            marker="replaying PureNumericDefault\n")
        run("compile-composition", strict + ["-o", "lemmas/H3ResidualF2f3/Composition.olean",
                                            "lemmas/H3ResidualF2f3/Composition.lean"], ROOT, empty=True)
        run("compile-signatures", strict + ["-o", "Signatures.olean", "Signatures.lean"], HERE, empty=True)
        run("kernel-composition", ["leanchecker", "-v", "lemmas.H3ResidualF2f3.Composition"], HERE,
            marker="replaying lemmas.H3ResidualF2f3.Composition\n")
        run("kernel-signatures", ["leanchecker", "-v", "Signatures"], HERE,
            marker="replaying Signatures\n")
        report = run("axioms", strict + ["Axioms.lean"], HERE)
        pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        found = {}
        for match in pattern.finditer(report):
            name, values = match.groups()
            require(name not in found, "duplicate axiom report")
            values = [x.strip() for x in (values or "").split(",") if x.strip()]
            require(set(values) <= {"propext", "Classical.choice", "Quot.sound"}, "unapproved axiom")
            found[name] = values
        require(set(found) == {"H3ResidualF2f3." + n for n in NAMES}
                and not pattern.sub("", report).strip(), "complete exact named axiom inventory")
        receipt["axioms"] = found
        require(before == {str(p.relative_to(ROOT)): digest(p) for p in sources}, "stable source bytes")
        receipt["objects"] = {str(p.relative_to(ROOT)): {"bytes": p.stat().st_size, "sha256": digest(p)}
            for p in [source.with_suffix(".olean"), HERE / "Signatures.olean", HERE / "deps/PureNumericDefault.olean"]}
        receipt["source_stable_at_end"] = True
        receipt["status"] = "VERIFIED_GENERIC_EXACT_RESIDUAL_COMPOSITION"
    except Exception as exc:
        receipt["status"] = "FAILED"
        receipt["failure"] = repr(exc)
        print(repr(exc), flush=True)
    finally:
        receipt["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        save()
    return 0 if receipt["status"] == "VERIFIED_GENERIC_EXACT_RESIDUAL_COMPOSITION" else 1


if __name__ == "__main__":
    raise SystemExit(main())
