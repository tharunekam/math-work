#!/usr/bin/env python3
"""Generate the exact row736 candidate with bounded, source-pinned commands.

All generated cursor values and Lean proof candidates remain UNVERIFIED.
The canonical fresh 7a76 gate is a separate step after a source checkpoint.
Original Witeg/d425/324f/ced9/f2f3 and 7a76 attribution is preserved.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import sys
import time

SESSION = "sess-20261214-0607-026b"
CLAIM = "e484f74ef691599648283cd64ad4d6520896d086"
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
RUNTIME_SHA = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
VERIFY_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
PACKED = int("40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f", 16)
PINNED = [
    ("inputs/PureNumericDefault.lean", "source/PureNumericDefault.lean", 350975,
     "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
     "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965"),
    ("inputs/Composition.lean", "source/lemmas/H3ResidualF2f3/Composition.lean", 10183,
     "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
     "99f5e92b51879b5abea45d88790fe29eb2442891"),
    ("inputs/Adapter.lean", "source/lemmas/H3SegmentedF2f3/Adapter.lean", 3935,
     "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
     "e39ffdc48eb1df5529125e4c224eaedcd7fee6df"),
    ("inputs/CellOrdinary19853.lean", "source/original/CellOrdinary19853.lean", 1260,
     "b6b2a69f49e3181a4a93badb1d0126580077495f312f371a7cda7034dfa5e89c",
     "db1ea806ca9eb0a092a57842a5d474560df53565"),
    ("review/ExpectedTypes736.lean", "source/ExpectedTypes736.lean", 1968,
     "cdcdc16e62c5d99815acb851616f8fe4c136d19d79d7fd27b5ffc9d17af9cd7f",
     "7a201711494cdf2fcade88b6b6afe2f310808d49"),
    ("generation/GenerateRow736.lean", "generation/GenerateRow736.lean", 3217,
     "6fa2e3cb73d5f20413b459299f866eeda99c8b9a8a30c82d286c622b0575ffc0",
     "b9590e178317b5acc29601470ecd7a44373e8b16"),
    ("generation/generate_modules.py", "generation/generate_modules.py", 6930,
     "ef46c4f0c30d36d3fcb2185a88a083f9018c80c9b239336cdff982c8ebf8f896",
     "feda327257bb914b719e6c33a5bfba85b516f810"),
]
DEPENDENCIES = [
    "PureNumericDefault",
    "lemmas.H3ResidualF2f3.Composition",
    "lemmas.H3SegmentedF2f3.Adapter",
]
PREFIX = "lemmas.E1052Session026b.Row736"
GENERATED = [PREFIX + ".Cursors"] + [PREFIX + ".Segment%02d" % i for i in range(30)] + [PREFIX + ".Final"]


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(raw):
    return {
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "duplicate JSON key: " + key)
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)


def natural(value):
    need(type(value) is int and value >= 0, "non-natural cursor field")


def cursor_data(raw):
    data = unique_json(raw)
    need(set(data) == {"session_id", "row", "w", "e", "mode", "position", "packed",
                      "cutoff", "actions", "chunk_fuel", "cursors"}, "cursor metadata keys")
    need(data["session_id"] == SESSION and
         (data["row"], data["w"], data["e"], data["mode"], data["position"]) ==
         (736, 19853, 53, "ordinary", 640), "wrong original row")
    need(data["packed"] == PACKED and data["cutoff"] == 2 ** (PACKED % 128) ==
         140737488355328, "wrong exact packed word/cutoff")
    word, digits = PACKED >> 7, []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    code = 0
    for digit in reversed(digits):
        code = digit + 9 * code
    need(len(digits) == data["actions"] == 933 and
         Counter(digits) == Counter({0: 84, 1: 315, 8: 534}) and
         data["chunk_fuel"] == 32, "wrong instruction stream or fuel")
    cursors = data["cursors"]
    need(type(cursors) is list and len(cursors) == 31, "expected31 complete cursors")
    for index, cursor in enumerate(cursors):
        need(type(cursor) is list and len(cursor) == 2 and type(cursor[0]) is list,
             "invalid cursor tuple")
        natural(cursor[1])
        need(cursor[1] == code // (9 ** min(32 * index, 933)),
             "cursor code suffix does not match original instruction stream")
        need(index == 30 or len(cursor[0]) > 0, "unexpected early terminal cursor")
        for item in cursor[0]:
            need(type(item) is list and len(item) == 2, "invalid pending item")
            natural(item[0])
            if item[1] is None:
                continue
            state = item[1]
            need(type(state) is dict and set(state) == {"lower", "tags", "ratio"},
                 "invalid pending state")
            natural(state["lower"])
            need(type(state["tags"]) is list, "invalid tags")
            for tag in state["tags"]:
                natural(tag)
            need(type(state["ratio"]) is list and len(state["ratio"]) == 2,
                 "invalid exact rational")
            for value in state["ratio"]:
                natural(value)
    need(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code],
         "initial cursor is not the original initial state")
    need(cursors[-1] == [[], 0], "final cursor is not exactly empty with zero code")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path, help="New, nonexistent working directory")
    parser.add_argument("--toolchain", required=True, type=Path)
    parser.add_argument("--source-commit", default=os.environ.get("GITHUB_SHA"))
    args = parser.parse_args()
    packet = args.packet.resolve(strict=True)
    runtime = args.toolchain.resolve(strict=True)
    work = args.work.resolve()
    need(not work.exists(), "refusing to overwrite prior generation work")
    need(args.source_commit and re.fullmatch(r"[0-9a-f]{40}", args.source_commit),
         "full input checkout commit required")
    work.mkdir(parents=True)
    source, generation, evidence = work / "source", work / "generation", work / "generation-evidence"
    for directory in [source, generation, evidence, evidence / "tmp"]:
        directory.mkdir()
    result = {
        "schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
        "source_commit": args.source_commit, "original_source_commit": ORIGINAL_COMMIT,
        "status": "FAILED_GENERATION", "row": 736,
        "proof_accepted": False, "stock_checker_verdict": None, "root_proved": False,
        "scope": "untrusted exact original row736 cursor/candidate generation only",
        "canonical_fresh_gate_required_after_source_checkpoint": True,
        "runtime_manifest_sha256": RUNTIME_SHA,
        "orchestrator": binding(Path(__file__).read_bytes()),
    }
    before = time.monotonic()
    recorder = None
    verifier = None

    def write_json(path, data):
        path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

    try:
        verify_path = packet / "harness" / "verify.py"
        verify_raw = verify_path.read_bytes()
        need(binding(verify_raw) == {
            "bytes": 26176, "sha256": VERIFY_SHA,
            "git_blob": "c9f4217694fffe739d449530ba513a704cc8c6be",
        }, "unchanged original7a76 verifier differs")
        (evidence / "verify.py").write_bytes(verify_raw)
        spec = importlib.util.spec_from_file_location("row736_frozen_verifier", evidence / "verify.py")
        need(spec is not None and spec.loader is not None, "unable to load frozen recorder")
        verifier = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(verifier)
        runtime_manifest, runtime_raw = verifier.read_pinned_json(
            runtime / "runtime-manifest.json", RUNTIME_SHA)
        (evidence / "runtime-manifest.json").write_bytes(runtime_raw)
        result["runtime_before"] = verifier.check_runtime(runtime, runtime_manifest)
        input_rows = []
        for src, dst, size, digest, blob in PINNED:
            origin = packet / src
            need(origin.is_file() and not origin.is_symlink() and
                 origin.resolve().is_relative_to(packet), "nonordinary packet input: " + src)
            raw = origin.read_bytes()
            expected = {"bytes": size, "sha256": digest, "git_blob": blob}
            need(binding(raw) == expected, "pinned input differs: " + src)
            destination = work / dst
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(raw)
            input_rows.append({"packet_path": src, "work_path": dst, **expected})
        original = source / "original" / "CellOrdinary19853.lean"
        (generation / "original-CellOrdinary19853.lean").write_bytes(original.read_bytes())
        result["inputs"] = input_rows
        env = {
            "PATH": str(runtime / "bin") + ":/usr/bin:/bin",
            "LEAN_PATH": str(source), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "TMPDIR": str(evidence / "tmp"),
        }
        recorder = verifier.Recorder(evidence, source, env, 3500)

        def bounded(label, argv):
            remaining = 2700 - (time.monotonic() - before)
            need(remaining > 0, "generation experiment exceeded2700seconds")
            return recorder.run(label, argv, min(300, remaining))

        checkout = bounded("input-checkout", ["git", "-C", str(packet), "rev-parse", "HEAD"])
        need(recorder.text(checkout, "stdout").strip() == args.source_commit and
             recorder.text(checkout, "stderr") == "", "actual packet checkout commit differs")
        lean = str(runtime / "bin" / "lean")
        strict = [lean, "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        available = set()
        for module in DEPENDENCIES:
            rel = module.replace(".", "/") + ".lean"
            verifier.source_audit((source / rel).read_bytes(), module, available)
            command = bounded("prepare-" + module, strict + ["-o", rel[:-5] + ".olean", rel])
            need(recorder.text(command, "stdout") == "" and recorder.text(command, "stderr") == "",
                 "preparation compile produced diagnostics")
            need((source / (rel[:-5] + ".olean")).is_file(), "preparation object missing")
            available.add(module)
        # Recorder's project selects the actual command working directory;
        # LEAN_PATH remains the immutable-dependency preparation stage.
        recorder.project = generation
        command = bounded("generate-untrusted-cursors", strict + ["--run", "GenerateRow736.lean"])
        need(recorder.text(command, "stderr") == "", "cursor generation emitted stderr")
        data = cursor_data((generation / "row736-cursors.json").read_bytes())
        command = bounded("emit-candidate-sources", [sys.executable, "-I", "generate_modules.py"])
        need(recorder.text(command, "stderr") == "", "candidate emission produced stderr")
        generated_manifest = unique_json((generation / "row736-generated-manifest.json").read_bytes())
        need(generated_manifest["session_id"] == SESSION and
             generated_manifest["original_manifest_index"] == 736 and
             generated_manifest["original_position"] == 640 and
             generated_manifest["original_source_sha256"] == PINNED[3][3] and
             generated_manifest["exact_actions"] == 933 and
             generated_manifest["action_counts"] == {"0": 84, "1": 315, "8": 534} and
             generated_manifest["segment_fuel"] == 32 and generated_manifest["segments"] == 30 and
             generated_manifest["pending_counts"] == [len(c[0]) for c in data["cursors"]],
             "emitter manifest does not describe the exact original row736")
        expected_paths = ["source/" + name.replace(".", "/") + ".lean" for name in GENERATED]
        need([row["path"] for row in generated_manifest["files"]] == expected_paths,
             "expected exact ordered32 generated module files")
        audits, candidate_rows = [], []
        for module, row in zip(GENERATED, generated_manifest["files"]):
            path = work / row["path"]
            need(path.is_file() and not path.is_symlink(), "nonordinary generated module")
            raw = path.read_bytes()
            actual = binding(raw)
            need(actual["sha256"] == row["sha256"], "generated manifest digest mismatch")
            audits.append(verifier.source_audit(raw, module, available))
            available.add(module)
            candidate_rows.append({"module": module, "path": str(path.relative_to(source)), **actual})
        audits.append(verifier.source_audit((source / "ExpectedTypes736.lean").read_bytes(),
                                           "ExpectedTypes736", available))
        expected_all = set(expected_paths) | {row["work_path"] for row in input_rows
                                               if row["work_path"].startswith("source/")}
        actual_all = {"source/" + str(path.relative_to(source)) for path in source.rglob("*.lean")}
        need(actual_all == expected_all and len(actual_all) == 37, "exact37-source snapshot differs")
        for src, dst, size, digest, blob in PINNED:
            expected = {"bytes": size, "sha256": digest, "git_blob": blob}
            need(binding((packet / src).read_bytes()) == expected and
                 binding((work / dst).read_bytes()) == expected,
                 "input changed during generation: " + src)
        need(binding((generation / "original-CellOrdinary19853.lean").read_bytes()) ==
             binding(original.read_bytes()), "generation original snapshot changed")
        need((packet / "harness" / "verify.py").read_bytes() == verify_raw,
             "verification helper changed during generation")
        need(binding(Path(__file__).read_bytes()) == result["orchestrator"],
             "orchestrator changed during generation")
        result["runtime_after"] = verifier.check_runtime(runtime, runtime_manifest)
        result["generated_sources"] = candidate_rows
        result["source_audits"] = audits
        result["cursor_json"] = binding((generation / "row736-cursors.json").read_bytes())
        result["generated_manifest"] = binding((generation / "row736-generated-manifest.json").read_bytes())
        result["dimensions"] = {
            "row": 736, "position": 640, "base": 19853, "exponent": 53, "mode": "ordinary",
            "instructions": 933, "segment_fuel": 32, "segments": 30,
            "cursors": 31, "generated_modules": 32, "staged_lean_files": 37,
            "final_cursor": [[], 0], "generated_placeholder_tokens": 0,
        }
        write_json(evidence / "candidate-source-bindings.json", {
            "session_id": SESSION, "input_source_commit": args.source_commit,
            "status": "GENERATED_UNVERIFIED_CANDIDATE", "proof_accepted": False,
            "sources": [{"path": str(path.relative_to(source)), **binding(path.read_bytes())}
                        for path in sorted(source.rglob("*.lean"))],
        })
        result["status"] = "GENERATED_UNVERIFIED_CANDIDATE"
    except BaseException as error:
        result["failure"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        result["elapsed_seconds"] = time.monotonic() - before
        if recorder is not None:
            result["commands_total"] = len(recorder.commands)
            result["commands_passed"] = sum(row["status"] == "passed" for row in recorder.commands)
        write_json(evidence / "generation-result.json", result)
        if verifier is not None:
            verifier.write_evidence_index(evidence)
        print(json.dumps({"status": result["status"],
                          "receipt": str(evidence / "generation-result.json"),
                          "failure": result.get("failure"),
                          "proof_accepted": False}), flush=True)
    return 0 if result["status"] == "GENERATED_UNVERIFIED_CANDIDATE" else 1


def interrupted(signum, _frame):
    raise InterruptedError("received signal" + str(signum))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    sys.exit(main())
