#!/usr/bin/env python3
"""Generate the exact row759 candidate with bounded, source-pinned commands.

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
CLAIM = '5a5a94d0e9a245b8a05fa69ace49060832fb2821'
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
RUNTIME_SHA = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
VERIFY_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
PACKED = int('76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35', 16)
PINNED = [('inputs/PureNumericDefault.lean', 'source/PureNumericDefault.lean', 350975, 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'), ('inputs/Composition.lean', 'source/lemmas/H3ResidualF2f3/Composition.lean', 10183, 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', '99f5e92b51879b5abea45d88790fe29eb2442891'), ('inputs/Adapter.lean', 'source/lemmas/H3SegmentedF2f3/Adapter.lean', 3935, '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'), ('inputs/CellOrdinary8521.lean', 'source/original/CellOrdinary8521.lean', 1359, '0e9562e656f7af0d2fd198bcec68c9d7b64e85f9d7535cd7d67db22298da3545', '8a17eba428faaa65d9989ca22674f75f9582c64e'), ('review/ExpectedTypes759.lean', 'source/ExpectedTypes759.lean', 2067, '3a02b155d3a4a267a864871ddff8d3e31719693106e015d6bb3b0f945cf5a424', '64f3cc1842f9b7ae66e5038f7e9b777afa429976'), ('generation/GenerateRow759.lean', 'generation/GenerateRow759.lean', 4127, 'e843b7a36f60bee83e4461c7ba0f8d3c926c5c6b83851151665008a06a52df02', '7ed08cd2979f2b9c499664465f4d98036ec89016'), ('generation/generate_modules.py', 'generation/generate_modules.py', 7288, 'f03f20531167cebd6310294c122ffe706bd5ebea63cd4ccb85c08c02aa272f31', '484e517b59d81e29300b89c5cebbd5f6df2fd2aa')]
DEPENDENCIES = [
    "PureNumericDefault",
    "lemmas.H3ResidualF2f3.Composition",
    "lemmas.H3SegmentedF2f3.Adapter",
]
PREFIX = "lemmas.E1052Session026b.Row759"
GENERATED = None  # Actual segment count is bound after cursor validation.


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
    need(set(data) == {"schema_version", "session_id", "row", "w", "e", "mode", "position", "packed",
                      "cutoff", "encoded_actions", "chunk_fuel", "max_segments",
                      "segments", "fully_terminated", "cursors"}, "cursor metadata keys")
    need(data["session_id"] == SESSION and
         (data["row"], data["w"], data["e"], data["mode"], data["position"]) ==
         (759, 8521, 53, "ordinary", 197), "wrong original row")
    need(data["packed"] == PACKED and data["cutoff"] == 2 ** (PACKED % 128) ==
         9007199254740992, "wrong exact packed word/cutoff")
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
    need(len(digits) == data["encoded_actions"] == 1070 and
         Counter(digits) == Counter({0: 78, 1: 392, 8: 600}) and
         data["chunk_fuel"] == 32, "wrong instruction stream or fuel")
    need(data["schema_version"] == 1 and data["max_segments"] == 64 and
         data["fully_terminated"] is True, "bounded completed full-cursor trace required")
    segments = data["segments"]
    need(type(segments) is int and 34 <= segments <= 64, "invalid observed segment count")
    cursors = data["cursors"]
    need(type(cursors) is list and len(cursors) == segments + 1, "complete cursor count differs")
    for index, cursor in enumerate(cursors):
        need(type(cursor) is list and len(cursor) == 2 and type(cursor[0]) is list,
             "invalid cursor tuple")
        natural(cursor[1])
        need(cursor[1] == code // (9 ** min(32 * index, 1070)),
             "cursor code suffix does not match original instruction stream")
        need(index == segments or len(cursor[0]) > 0, "unexpected early terminal cursor")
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
        "status": "FAILED_GENERATION", "row": 759,
        "proof_accepted": False, "stock_checker_verdict": None, "root_proved": False,
        "scope": "untrusted exact original row759 cursor/candidate generation only",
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
        spec = importlib.util.spec_from_file_location("row759_frozen_verifier", evidence / "verify.py")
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
        original = source / "original" / "CellOrdinary8521.lean"
        (generation / "original-CellOrdinary8521.lean").write_bytes(original.read_bytes())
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
        command = bounded("generate-untrusted-cursors", strict + ["--run", "GenerateRow759.lean"])
        need(recorder.text(command, "stderr") == "", "cursor generation emitted stderr")
        data = cursor_data((generation / "row759-cursors.json").read_bytes())
        segments = data["segments"]
        generated = [PREFIX + ".Cursors"] + [PREFIX + ".Segment%02d" % i
            for i in range(segments)] + [PREFIX + ".Final"]
        command = bounded("emit-candidate-sources", [sys.executable, "-I", "generate_modules.py"])
        need(recorder.text(command, "stderr") == "", "candidate emission produced stderr")
        generated_manifest = unique_json((generation / "row759-generated-manifest.json").read_bytes())
        need(generated_manifest["session_id"] == SESSION and
             generated_manifest["original_manifest_index"] == 759 and
             generated_manifest["original_position"] == 197 and
             generated_manifest["original_source_sha256"] == PINNED[3][3] and
             generated_manifest["exact_actions"] == 1070 and
             generated_manifest["action_counts"] == {"0": 78, "1": 392, "8": 600} and
             generated_manifest["segment_fuel"] == 32 and generated_manifest["segments"] == segments and
             generated_manifest["pending_counts"] == [len(c[0]) for c in data["cursors"]],
             "emitter manifest does not describe the exact original row759")
        expected_paths = ["source/" + name.replace(".", "/") + ".lean" for name in generated]
        need([row["path"] for row in generated_manifest["files"]] == expected_paths,
             "expected exact observed ordered generated module files")
        audits, candidate_rows = [], []
        for module, row in zip(generated, generated_manifest["files"]):
            path = work / row["path"]
            need(path.is_file() and not path.is_symlink(), "nonordinary generated module")
            raw = path.read_bytes()
            actual = binding(raw)
            need(actual["sha256"] == row["sha256"], "generated manifest digest mismatch")
            audits.append(verifier.source_audit(raw, module, available))
            available.add(module)
            candidate_rows.append({"module": module, "path": str(path.relative_to(source)), **actual})
        audits.append(verifier.source_audit((source / "ExpectedTypes759.lean").read_bytes(),
                                           "ExpectedTypes759", available))
        expected_all = set(expected_paths) | {row["work_path"] for row in input_rows
                                               if row["work_path"].startswith("source/")}
        actual_all = {"source/" + str(path.relative_to(source)) for path in source.rglob("*.lean")}
        need(actual_all == expected_all and len(actual_all) == segments + 7, "exact observed source snapshot differs")
        for src, dst, size, digest, blob in PINNED:
            expected = {"bytes": size, "sha256": digest, "git_blob": blob}
            need(binding((packet / src).read_bytes()) == expected and
                 binding((work / dst).read_bytes()) == expected,
                 "input changed during generation: " + src)
        need(binding((generation / "original-CellOrdinary8521.lean").read_bytes()) ==
             binding(original.read_bytes()), "generation original snapshot changed")
        need((packet / "harness" / "verify.py").read_bytes() == verify_raw,
             "verification helper changed during generation")
        need(binding(Path(__file__).read_bytes()) == result["orchestrator"],
             "orchestrator changed during generation")
        result["runtime_after"] = verifier.check_runtime(runtime, runtime_manifest)
        result["generated_sources"] = candidate_rows
        result["source_audits"] = audits
        result["cursor_json"] = binding((generation / "row759-cursors.json").read_bytes())
        result["generated_manifest"] = binding((generation / "row759-generated-manifest.json").read_bytes())
        result["dimensions"] = {
            "row": 759, "position": 197, "base": 8521, "exponent": 53, "mode": "ordinary",
            "instructions": 1070, "segment_fuel": 32, "segments": segments,
            "cursors": segments + 1, "generated_modules": segments + 2, "staged_lean_files": segments + 7,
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
