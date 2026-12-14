#!/usr/bin/env python3
"""Authenticate the actual hosted row718 artifact without executing Lean or artifact code.
Only the original ordinary19961 position/accepted/closed triple can be accepted.
This reader uses the original artifact ZIP, not unretrieved job-log export frames.
"""
from __future__ import annotations
import argparse
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import shlex
import stat
import sys
import traceback
import zipfile
from datetime import datetime, timezone

SESSION = "sess-20261214-0410-df99"
SCOPE = "h3_ordinary19961_row718_df99"
PREFIX = "verification/erdos1052/session-df99/row718"
HEAD = "16fc18f645e4f699cf035bd1fe4715b70182b305"
TREE = "54f94addbcb6c4810bb12012624f85d8e57defa1"
PARENT = "5ffbacd08525ab85e169adf7b4a39acb4ee2d7b7"
CLAIM = "a2ea2ceeb20e9fa723ff287722237e1afbc03626"
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
RUN = 49246934919
JOB = 151507105795
WORKFLOW_ID = 453218459
ARTIFACT = 16731119015
ZIP_BYTES = 5876698
ZIP_SHA = "ef3fb4616e95aa90d6bc1185f3bfa3661911168109107cf52cbe2d0d8cd4664c"
BINDING_STATUS = "BOUND_ACTUAL_COMPLETED_ARTIFACT"
SOURCE_FREEZE = "2f72b78b2394c88633f016bfc5fc123125db22a2"
SEGMENTS = 27
SOURCE_MODULES = SEGMENTS + 6 if type(SEGMENTS) is int else None
PROOF_COMMANDS = 2 * SEGMENTS + 15 if type(SEGMENTS) is int else None
AXIOM_REPORTS = SEGMENTS + 23 if type(SEGMENTS) is int else None
NATIVE_OBJECTS = SEGMENTS + 7 if type(SEGMENTS) is int else None
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
WORKFLOW_PATH = ".github/workflows/e1052-row718-df99.yml"
REPO = "tharunekam/math-work"
META_SHA = "c2b14a5d71b4c25631125083003c1afea6897c76ffd860b092a1663ee7a16c40"
PINS = {'verification/erdos1052/session-df99/row718/inputs/PureNumericDefault.lean': {'bytes': 350975, 'sha256': 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'git_blob': '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'}, 'verification/erdos1052/session-df99/row718/inputs/Composition.lean': {'bytes': 10183, 'sha256': 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', 'git_blob': '99f5e92b51879b5abea45d88790fe29eb2442891'}, 'verification/erdos1052/session-df99/row718/inputs/Adapter.lean': {'bytes': 3935, 'sha256': '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'git_blob': 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'}, 'verification/erdos1052/session-df99/row718/inputs/CellOrdinary19961.lean': {'bytes': 1188, 'sha256': '11c939e6e6846d173c580ecb13f8c334c44388121c85730ff5bf799a6939f2a6', 'git_blob': '793d8d0294470c6fda8da6ce5c961cda84d351ca'}, 'verification/erdos1052/session-df99/row718/GenerateRow718.lean': {'bytes': 3965, 'sha256': 'ad4bcc81fc7884f7f4f924436e2759b12f8aeb3f372c0b4acc4491d2630c207a', 'git_blob': 'f7f022a4fcf5b2329c0de6dd60d614ed390a4acc'}, 'verification/erdos1052/session-df99/row718/emit.py': {'bytes': 15697, 'sha256': '1a2ffbe11bc7c9b63afd9b75047950600a8f0f0b489f3bf61ac463befa2f19cd', 'git_blob': 'e476e6e9103b8264f5170e13ce5cec50805316a9'}, 'verification/erdos1052/session-df99/row718/Row718Contract.lean': {'bytes': 1780, 'sha256': 'cf65016917a376c201e91b7f556fe9b5cddbf99407bb80f7aaa4ce624aaadf84', 'git_blob': '23a5386342be470ffddca04cbd286e97f7ae633a'}, 'verification/erdos1052/session-df99/row718/ci/verify.py': {'bytes': 26176, 'sha256': 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044', 'git_blob': 'c9f4217694fffe739d449530ba513a704cc8c6be'}, 'verification/erdos1052/session-df99/row718/ci/run_row.py': {'bytes': 20068, 'sha256': '67610315f1578689b49d40c355057c3ed1cda7bc622487ab3f2d7a1605adb0ba', 'git_blob': '67d77fd75d75a4dd5212bc04bfd0f31d25165ffe'}, 'verification/erdos1052/session-df99/row718/ci/request.json': {'bytes': 4167, 'sha256': 'ec8c1d2eec27048d7191c7425d2c47ef5b37b17afed56323fc3b94aa0ff773a8', 'git_blob': '7df35fa84d6d487074d267205651676baa6ba25c'}, '.github/workflows/e1052-row718-df99.yml': {'bytes': 5424, 'sha256': '3a260c54e455db14239446340b9c268670d193450c9577cf754ae03faef272f9', 'git_blob': '6b5ac1ed0caccda4743bfeafaf19230023247959'}}
PACKED = '0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37'
NS = "E1052SessionDf99.Row718"
MOD = "lemmas.E1052SessionDf99.Row718"
ONS = "E1052H3Ced9.Remaining.Ordinary19961"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
BINARY_SHA = {"bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550", "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
BASE_TARGETS = ["H3ResidualF2f3.residual_singleton","H3ResidualF2f3.child_splice","H3ResidualF2f3.decode_succ","H3ResidualF2f3.advance_preserves_residual","H3ResidualF2f3.compose_segments","H3ResidualF2f3.decode_of_advance","H3ResidualF2f3.decode_of_segment_and_residual","H3ResidualF2f3.run_of_residual","H3ResidualF2f3.run_of_advance","H3ResidualF2f3.test_of_residual","H3ResidualF2f3.test_of_advance","H3SegmentedF2f3.cachedAdvance_eq","H3SegmentedF2f3.checkSegment_sound","H3SegmentedF2f3.checkSegment_preserves_residual"]
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = '/-!\nExact original E1052 H3 packet row718, ordinary19961, table position645.\nSession: sess-20261214-0410-df99.\nOriginal search/certificate credits remain in PureNumericDefault.\nExact residual composition and cached adapter are by f2f3.\nFull-cursor segmentation pattern is from released row607 by session7a76.\nGenerated data is untrusted; each full transition is proved by decide +kernel.\nOnly the original position/test/search-closure triple is in scope.\n-/\n'


CHECKS = []
REPORT = {
    "schema_version": 1, "reviewer": "/root/root_review", "session_id": SESSION,
    "scope": SCOPE, "authentication_passed": False, "row718_triple_accepted": False,
    "new_lean_execution": False, "whole_H3_proved": False, "registered_root_proved": False,
    "stock_checker_verdict": None, "upstream_publication": None,
    "source_commit": None, "actual_job_log_frames_received": False,
    "actual_job_log_end_marker_authenticated": False,
    "basis": "Original GitHub artifact ZIP plus independently fetched terminal metadata and frozen control bytes."
}

def need(ok, label):
    CHECKS.append({"check": label, "passed": bool(ok)})
    if not ok:
        raise ValueError(label)

def bind(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def pairs(items):
    obj = {}
    for key, value in items:
        if key in obj:
            raise ValueError("Duplicate JSON key: " + key)
        obj[key] = value
    return obj

def strict(raw):
    def constant(text):
        raise ValueError("Non-finite JSON constant: " + text)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)

def encoded(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()

def path_ok(name):
    need(type(name) is str and name and "\\" not in name and "\0" not in name,
         "ordinary nonempty path: " + repr(name))
    p = PurePosixPath(name)
    need(not p.is_absolute() and str(p) == name and
         all(x not in ("", ".", "..") for x in p.parts), "canonical safe path: " + name)
    return name

def nat(x, label, bits=8192):
    need(type(x) is int and 0 <= x and x.bit_length() <= bits, "natural " + label)
    return x

def number(x, label):
    need(type(x) in (int, float) and math.isfinite(x) and x >= 0, "finite nonnegative " + label)
    return x

def utc(value):
    need(type(value) is str, "timestamp is text")
    dt = datetime.fromisoformat(value.replace("Z", "+00:00"))
    need(dt.tzinfo is not None, "timestamp has UTC offset")
    return dt.astimezone(timezone.utc)

def matches(raw, row, label, git=True):
    actual = bind(raw)
    keys = ("bytes", "sha256", "git_blob") if git else ("bytes", "sha256")
    need(all(actual[k] == row[k] for k in keys), "exact bytes and hashes: " + label)
    return actual

def read_regular(path):
    need(path.is_file() and not path.is_symlink(), "regular local input: " + str(path))
    return path.read_bytes()

def check_metadata(raw):
    need(bind(raw)["sha256"] == META_SHA, "exact independently retrieved API snapshot")
    meta = strict(raw)
    need(meta["schema_version"] == 1 and meta["session_id"] == SESSION, "metadata schema/session")
    run, jobs, artifacts, activation = (meta[k] for k in ("run", "jobs", "artifacts", "activation"))
    for key, value in {"id": RUN, "run_attempt": 1, "workflow_id": WORKFLOW_ID,
                       "head_sha": HEAD, "head_branch": BRANCH, "path": WORKFLOW_PATH,
                       "status": "completed", "conclusion": "success", "event": "push"}.items():
        need(run[key] == value, "terminal run " + key)
    need(run["repository"]["full_name"] == REPO, "run repository")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "exact one-job workflow")
    job = jobs["jobs"][0]
    for key, value in {"id": JOB, "run_id": RUN, "run_attempt": 1, "head_sha": HEAD,
                       "head_branch": BRANCH, "name": "verify", "status": "completed",
                       "conclusion": "success"}.items():
        need(job[key] == value, "terminal job " + key)
    expected_steps = [
        "Set up job", "Record that verification is pending",
        "Check out this exact control activation",
        "Verify frozen controls and run the exact bounded proof",
        "Export complete public text evidence for offline recovery",
        "Preserve all actual results and independent native objects",
        "Post Check out this exact control activation", "Complete job"]
    need([s["name"] for s in job["steps"]] == expected_steps, "exact successful workflow step inventory")
    need(all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]),
         "all actual workflow steps succeeded")
    start, end = utc(job["started_at"]), utc(job["completed_at"])
    need(start <= end and end <= utc(run["updated_at"]), "terminal metadata time order")
    need(activation["sha"] == HEAD and activation["tree"]["sha"] == TREE and
         [p["sha"] for p in activation["parents"]] == [PARENT], "activation commit/tree/single parent")
    need(len(artifacts["artifacts"]) == 1, "one actual artifact")
    artifact = artifacts["artifacts"][0]
    for key, value in {"id": ARTIFACT, "name": f"e1052-row718-df99-{RUN}-1",
                       "size_in_bytes": ZIP_BYTES, "digest": "sha256:" + ZIP_SHA,
                       "expired": False}.items():
        need(artifact[key] == value, "artifact API " + key)
    ar = artifact["workflow_run"]
    need(ar["id"] == RUN and ar["head_sha"] == HEAD and ar["head_branch"] == BRANCH,
         "artifact belongs to actual activation/run")
    need(meta["workflow_binding"] == PINS[WORKFLOW_PATH], "actual activation workflow binding")
    for key in ("run", "jobs", "activation"):
        item = meta["raw_responses"][key]
        matches(item["content"].encode(), item, "raw API " + key)
        need(strict(item["content"]) == meta[key], "raw API object equality: " + key)
    REPORT["github"] = {"run_id": RUN, "attempt": 1, "job_id": JOB, "workflow_id": WORKFLOW_ID,
                        "activation": HEAD, "tree": TREE, "parent": PARENT,
                        "artifact_id": ARTIFACT, "artifact_bytes": ZIP_BYTES,
                        "artifact_sha256": ZIP_SHA, "run_conclusion": "success",
                        "job_conclusion": "success", "job_started_at": job["started_at"],
                        "job_completed_at": job["completed_at"],
                        "artifact_expires_at": artifact["expires_at"]}
    return meta, job

def load_zip(path):
    raw = read_regular(path)
    need(len(raw) == ZIP_BYTES and hashlib.sha256(raw).hexdigest() == ZIP_SHA,
         "actual downloaded artifact exact bytes and API SHA256")
    files, directory_rows, raw_rows = {}, [], []
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        need(0 < len(infos) <= 4096, "bounded complete ZIP member inventory")
        seen, total = set(), 0
        for info in infos:
            name = info.filename
            need(info.orig_filename == name, "ZIP original filename has no NUL truncation: " + repr(info.orig_filename))
            need(name not in seen, "no duplicate ZIP member: " + name)
            seen.add(name)
            need(not (info.flag_bits & 1) and info.compress_type in
                 (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ordinary ZIP encoding: " + name)
            if info.is_dir():
                path_ok(name[:-1])
                need(info.file_size == 0, "empty ZIP directory: " + name)
                mode = (info.external_attr >> 16) & 0xffff
                need(stat.S_IFMT(mode) in (0, stat.S_IFDIR), "ZIP directory type: " + name)
                directory_rows.append({"path": name, "mode": mode, "crc32": info.CRC})
                continue
            path_ok(name)
            mode = (info.external_attr >> 16) & 0xffff
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG), "ZIP member is not symlink/device: " + name)
            need(0 <= info.file_size <= 32 * 1024 * 1024, "bounded ZIP member: " + name)
            total += info.file_size
            need(total <= 256 * 1024 * 1024, "bounded aggregate ZIP expansion")
            data = archive.read(info)
            need(len(data) == info.file_size, "ZIP full read and CRC validation: " + name)
            files[name] = data
            raw_rows.append({"path": name, **bind(data), "mode": mode,
                             "crc32": info.CRC, "compressed_bytes": info.compress_size})
    anchors = [p for p in files if p == "controller-receipt.json" or p.endswith("/controller-receipt.json")]
    need(len(anchors) == 1, "unique controller receipt root")
    prefix = anchors[0][:-len("controller-receipt.json")]
    need(prefix in ("", "result/"), "only documented artifact root normalization")
    need(all(p.startswith(prefix) for p in files), "every ZIP member belongs to one result root")
    files = {p[len(prefix):]: v for p, v in files.items()}
    need(len(files) == len(raw_rows), "root normalization is bijective")
    for p in files:
        path_ok(p)
    REPORT["zip"] = {"root_prefix": prefix, "files": len(files), "directories": len(directory_rows),
                     "uncompressed_file_bytes": total, "members": raw_rows,
                     "directory_inventory": directory_rows}
    return files

def export_inventory(files):
    expected = []
    excluded = []
    native_suffixes = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".c", ".o")
    for p in sorted(files, key=lambda p: PurePosixPath(p).parts):
        leaf = PurePosixPath(p).name
        if p == "export-manifest.json":
            continue
        if (leaf.endswith(".tmp") or
            (PurePosixPath(p).parts[:2] == ("proof", "project") and leaf != "VerificationAxiomAudit.lean") or
            leaf.endswith(native_suffixes)):
            excluded.append(p)
            continue
        expected.append({"path": p, **bind(files[p])})
    need(len(expected) <= 1024 and sum(r["bytes"] for r in expected) <= 64 * 1024 * 1024,
         "public export bounds preserved")
    raw = files["export-manifest.json"]
    need(raw == encoded(expected), "complete export manifest exact serialized inventory")
    payloads = [("export-manifest.json", raw)] + [(r["path"], files[r["path"]]) for r in expected]
    end = {"files": len(payloads),
           "parts": sum(max(1, (len(data) + 11999) // 12000) for _, data in payloads),
           "total_file_bytes": sum(len(data) for _, data in payloads),
           "manifest_sha256": hashlib.sha256(raw).hexdigest()}
    REPORT["export"] = {"complete_public_inventory_authenticated_from_zip": True,
                        "manifest": bind(raw), "file_inventory": expected,
                        "excluded_native_or_duplicate_files": excluded,
                        "expected_end_marker_derived_from_actual_zip": end,
                        "actual_job_log_frames_received": False,
                        "actual_job_log_end_marker_authenticated": False,
                        "note": "This reader authenticates the original artifact and its exact export manifest; actual job-log frames and end marker have not been read."}
    return expected

def check_controls(files, controller):
    rows = [{"path": p, **v} for p, v in PINS.items()]
    before = controller["tracked_before"]
    after = controller["tracked_after"]
    need(before == after and len(before) == len(PINS), "all eleven tracked controls invariant")
    need({r["path"] for r in before} == set(PINS) and len({r["path"] for r in before}) == len(PINS),
         "exact tracked control paths")
    expected_control_paths = {"controls/" + p for p in PINS}
    need({p for p in files if p.startswith("controls/")} == expected_control_paths,
         "complete exact frozen control inventory")
    for row in before:
        rel = row["path"]
        need(row == {"path": rel, **PINS[rel]}, "recorded activation Git blob and SHA pin: " + rel)
        matches(files["controls/" + rel], PINS[rel], "frozen activation control " + rel)
    for name in ("ci/run_row.py", "ci/verify.py", "emit.py"):
        import ast
        ast.parse(files["controls/" + PREFIX + "/" + name].decode(), filename=name)
    request = strict(files["controls/" + PREFIX + "/ci/request.json"])
    need(request["scope"] == SCOPE and request["claim_commit"] == CLAIM and
         request["owned_theorems"] == [ONS + "." + x for x in ("position", "accepted", "closed")],
         "original claimed scope and exact public names")
    need(request["row"] == 718 and request["w"] == 19961 and request["e"] == 53 and
         request["mode"] == "ordinary" and request["position"] == 645 and
         request["encoded_actions"] == 830 and request["chunk_fuel"] == 32 and
         request["max_segments"] == 64, "exact original request fields")
    return request


def natural_literal(value):
    return str(nat(value, "full cursor component"))

def state_literal(state):
    need(type(state) is dict and set(state) == {"lower", "tags", "ratio"},
         "complete State field inventory")
    need(type(state["tags"]) is list and len(state["tags"]) <= 128, "complete bounded State tags")
    need(type(state["ratio"]) is list and len(state["ratio"]) == 2, "complete Fraction numerator/denominator")
    tags = ", ".join(natural_literal(x) for x in state["tags"])
    ratio = ", ".join(natural_literal(x) for x in state["ratio"])
    return f"⟨{natural_literal(state['lower'])}, [{tags}], ⟨{ratio}⟩⟩"

def cursor_literal(cursor):
    need(type(cursor) is list and len(cursor) == 2 and type(cursor[0]) is list and len(cursor[0]) <= 256,
         "complete bounded Cursor pair/worklist")
    values = []
    for item in cursor[0]:
        need(type(item) is list and len(item) == 2, "full pending (depth, optional State) pair")
        state = "none" if item[1] is None else "some " + state_literal(item[1])
        values.append("(" + natural_literal(item[0]) + ", " + state + ")")
    return "([" + ",\n    ".join(values) + "], " + natural_literal(cursor[1]) + ")"

def full_cursor_input(files):
    raw = files["generation/row718-cursors.json"]
    need(len(raw) <= 8 * 1024 * 1024, "bounded actual cursor input")
    data = strict(raw)
    fixed = {"schema_version": 1, "session_id": SESSION, "row": 718, "w": 19961,
             "e": 53, "mode": "ordinary", "position": 645, "packed": int(PACKED, 16),
             "cutoff": 36028797018963968, "encoded_actions": 830, "chunk_fuel": 32,
             "max_segments": 64}
    need(set(data) == set(fixed) | {"segments", "fully_terminated", "cursors"},
         "exact cursor data schema")
    for key, expected in fixed.items():
        need(type(data[key]) is type(expected) and data[key] == expected,
             "original full cursor field: " + key)
    need(data["fully_terminated"] is True, "generator records exact termination")
    n = data["segments"]
    need(type(n) is int and n == SEGMENTS, "exact actual bound row718 segment inventory")
    cursors = data["cursors"]
    need(type(cursors) is list and len(cursors) == n + 1, "complete actual boundary cursor inventory")
    word, digits = int(PACKED, 16) >> 7, []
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
    need(len(digits) == 830 and {d: digits.count(d) for d in (0, 1, 8)} == {0: 67, 1: 291, 8: 472},
         "all 830 exact packed instruction digits")
    need((int(PACKED, 16) % 128) == 55 and 2 ** 55 == data["cutoff"],
         "original table position and numerical cutoff")
    need(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code],
         "initial cursor exactly original pending State and instruction code")
    need(cursors[-1] == [[], 0], "terminal cursor includes empty full worklist AND zero code")
    literals = []
    for i, cursor in enumerate(cursors):
        literals.append(cursor_literal(cursor))
        need(cursor[1] == code // (9 ** (32 * i)), "exact remaining instruction suffix at boundary " + str(i))
        need(i == n or bool(cursor[0]), "no prematurely empty intermediate worklist " + str(i))
    REPORT["cursor"] = {"input": bind(raw), "segments": n, "boundary_cursors": len(cursors),
                         "encoded_digits": 830, "segment_fuel": 32, "capacity": 32 * n,
                         "terminal": [[], 0], "actual_action_count_claimed": None,
                         "pending_counts": [len(c[0]) for c in cursors],
                         "implicit_zero_actions": "Preserved by full pending cursors and checked fuel32 transitions until ([],0)."}
    return data, literals

def expected_sources(files, data, literals):
    n, cutoff = data["segments"], data["cutoff"]
    sources = []
    raw_by_path = {}
    def add(module, body):
        raw = body.encode() if isinstance(body, str) else body
        path = module.replace(".", "/") + ".lean"
        need(len(raw) <= 524288 and path not in raw_by_path, "bounded unique exact source: " + path)
        raw_by_path[path] = raw
        sources.append({"module": module, "path": path, **bind(raw)})
    for name, module in [
        ("PureNumericDefault.lean", "PureNumericDefault"),
        ("Composition.lean", "lemmas.H3ResidualF2f3.Composition"),
        ("Adapter.lean", "lemmas.H3SegmentedF2f3.Adapter")]:
        add(module, files["controls/" + PREFIX + "/inputs/" + name])
    body = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + CREDIT
    body += f"\nnamespace {NS}\n\nopen WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    for i, literal in enumerate(literals):
        body += f"def cursor{i:02} : Cursor :=\n  {literal}\n\n"
    body += f"theorem initial : cursor00 =\n    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],\n      WitegNumericInstructions.expand ({PACKED} >>> 7)) := by decide +kernel\n\n"
    body += f"theorem cutoff_exact : 2 ^ ({PACKED} % 128) = {cutoff} := by decide +kernel\n\n"
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 19961 53 .ordinary).tailCap\n      (WitegDyadicFast.fastTable 19961 53 {cutoff}))\n    (makeConfig 19961 53 .ordinary) c.1 c.2\n\nend {NS}\n"
    add(MOD + ".Cursors", body)
    for i in range(n):
        body = f"import {MOD}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NS}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 19961 53 .ordinary\n      {cutoff} 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NS}\n"
        add(MOD + f".Segment{i:02}", body)
    body = "".join(f"import {MOD}.Segment{i:02}\n" for i in range(n)) + "\n" + CREDIT
    body += f"\nnamespace {NS}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(n):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary\n        {cutoff} 32 cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"end {NS}\n\nnamespace {ONS}\n\n"
    body += f"open WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 {NS}\n\n" + LIMITS + "\n"
    body += f"theorem position : ordinaryRows[645]? = some 19961 ∧\n    ordinaryCells[645]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .ordinary 19961 {PACKED} = true := by\n  apply test_of_residual .ordinary 19961 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 19961 53 .ordinary).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {ONS}\n"
    add(MOD + ".Final", body)
    add("review.Row718Contract", files["controls/" + PREFIX + "/Row718Contract.lean"])
    original = files["controls/" + PREFIX + "/inputs/CellOrdinary19961.lean"]
    raw_by_path["original/CellOrdinary19961.lean"] = original
    targets = list(BASE_TARGETS) + [NS + ".initial", NS + ".cutoff_exact"]
    targets += [NS + f".segment{i:02}" for i in range(n)]
    targets += [NS + ".residual_closed"]
    targets += [ONS + "." + x for x in ("position", "accepted", "closed")]
    targets += [NS + "Review." + x for x in ("position_exact", "accepted_exact", "closed_exact")]
    manifest = {
        "schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
        "source_commit": None, "original_source_commit": ORIGINAL_COMMIT,
        "scope": SCOPE,
        "scope_description": "Original E1052 H3 packet row 718 only: ordinary-table index 645, base 19961, unchanged original position/accepted/closed theorem names and literal types. No whole-H3, stock-checker, publication, or merge verdict.",
        "sources": sources, "inputs": [{"path": "original/CellOrdinary19961.lean", **bind(original)}],
        "contract_module": "review.Row718Contract", "axiom_targets": targets
    }
    raw_manifest = encoded(manifest)
    need(files["generated-sources/source-manifest.json"] == raw_manifest,
         "actual source manifest equals complete independently reconstructed graph")
    need(files["proof/source-manifest.json"] == raw_manifest, "verifier copied exact complete source manifest")
    need(files["generated-sources/source-manifest.sha256"] == (bind(raw_manifest)["sha256"] + "\n").encode(),
         "generated source manifest SHA receipt")
    generated_paths = {p[len("generated-sources/"):] for p in files if p.startswith("generated-sources/")}
    need(generated_paths == set(raw_by_path) | {"source-manifest.json", "source-manifest.sha256", "generation-binding.json"},
         "no missing or extra generated source/input files")
    for path, raw in raw_by_path.items():
        need(files["generated-sources/" + path] == raw, "exact original/derived source bytes: " + path)
        need(files["proof/project/" + path] == raw, "fresh proof snapshot uses identical source: " + path)
    final = raw_by_path[MOD.replace(".", "/") + "/Final.lean"].decode()
    original_text = original.decode()
    for name in ("position", "accepted", "closed"):
        pattern = r"\btheorem\s+" + name + r"\s*:\s*([\s\S]*?)\s*:="
        original_types = re.findall(pattern, original_text)
        final_types = re.findall(pattern, final)
        need(len(original_types) == len(final_types) == 1 and
             re.sub(r"\s+", "", original_types[0]) == re.sub(r"\s+", "", final_types[0]),
             "unchanged original literal theorem signature: " + ONS + "." + name)
    binding = strict(files["generated-sources/generation-binding.json"])
    expected_binding = {
        "schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
        "status": "GENERATED_UNVERIFIED", "source_commit": None,
        "generated_sources_committed": False, "proof_accepted": False,
        "stock_checker_verdict": None, "upstream_publication": None,
        "input_data": bind(files["generation/row718-cursors.json"]),
        "emitter": PINS[PREFIX + "/emit.py"],
        "original_target": {"source_commit": ORIGINAL_COMMIT,
                            "path": "lemmas/E1052H3Ced9/remaining/CellOrdinary19961.lean",
                            **PINS[PREFIX + "/inputs/CellOrdinary19961.lean"]},
        "contract": PINS[PREFIX + "/Row718Contract.lean"],
        "verifier_sha256": PINS[PREFIX + "/ci/verify.py"]["sha256"],
        "source_manifest": bind(raw_manifest), "encoded_actions": 830, "segment_fuel": 32,
        "segments": n, "full_cursor_fuel_capacity": 32 * n, "actual_actions": None,
        "action_note": "830 encoded digits are not the count of all actions. Implicit zero opcodes continue until the full cursor is ([],0); each segment theorem checks fuel32 including that tail.",
        "pending_counts": [len(c[0]) for c in data["cursors"]],
        "terminal_cursor": [[], 0], "candidate_modules": n + 2,
        "source_modules": n + 6, "expected_commands": 2 * n + 15,
        "named_axiom_reports": n + 23, "independent_literal_contracts": 3,
        "original_public_theorems": [ONS + "." + x for x in ("position", "accepted", "closed")],
        "sources": sources
    }
    need(binding == expected_binding, "honest generation provenance exactly bound to all actual bytes")
    REPORT["sources"] = {"manifest": bind(raw_manifest), "modules": len(sources),
                          "inputs": manifest["inputs"], "source_inventory": sources,
                          "exact_public_theorems": expected_binding["original_public_theorems"],
                          "independent_literal_contracts": 3, "source_commit": None}
    return manifest, raw_by_path

require = need
NAME_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
BAD_TOKENS = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b")
BAD_COMMANDS = re.compile(r"(?m)^\s*(?:#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)")

def code_only(text: str) -> str:
    """Mask nested Lean comments and strings while preserving line positions."""
    result = list(text)
    index = 0
    depth = 0
    in_string = False
    line_comment = False
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if line_comment:
            if char == "\n":
                line_comment = False
            else:
                result[index] = " "
        elif depth:
            if pair == "/-":
                result[index:index + 2] = "  "
                depth += 1
                index += 1
            elif pair == "-/":
                result[index:index + 2] = "  "
                depth -= 1
                index += 1
            elif char != "\n":
                result[index] = " "
        elif in_string:
            if char == "\\" and index + 1 < len(text):
                result[index:index + 2] = "  "
                index += 1
            else:
                if char == '"':
                    in_string = False
                if char != "\n":
                    result[index] = " "
        elif pair == "--":
            result[index:index + 2] = "  "
            line_comment = True
            index += 1
        elif pair == "/-":
            result[index:index + 2] = "  "
            depth = 1
            index += 1
        elif char == '"':
            result[index] = " "
            in_string = True
        index += 1
    require(not depth and not in_string, "Unterminated Lean comment or string")
    return "".join(result)


def source_audit(data: bytes, module: str, available: set[str]) -> dict:
    code = code_only(data.decode("utf-8"))
    bad = BAD_TOKENS.search(code)
    require(bad is None, f"Disallowed source token in {module}: {bad.group(0) if bad else ''}")
    bad = BAD_COMMANDS.search(code)
    require(bad is None, f"Unexpected executable/metaprogramming command in {module}: {bad.group(0) if bad else ''}")
    for name, value in re.findall(r"\bset_option\s+(warningAsError|Elab\.async)\s+(\S+)", code):
        require((name, value) in {("warningAsError", "true"), ("Elab.async", "false")},
                f"Strict option overridden in {module}: {name} {value}")
    imports = []
    for line in code.splitlines():
        match = re.fullmatch(r"\s*import\s+(.+?)\s*", line)
        if match:
            for imported in match.group(1).split():
                require(NAME_RE.fullmatch(imported) is not None, f"Unsupported import in {module}: {line}")
                require(imported == "Init" or imported.startswith("Init.") or imported in available,
                        f"Unpinned or out-of-order import {imported} in {module}")
                imports.append(imported)
    require(bool(imports), f"Module lacks a supported explicit import: {module}")
    return {"module": module, "imports": imports, "disallowed_tokens": [], "strict_options_preserved": True}


def source_invariants(manifest, raw_sources, result):
    rows, available = [], set()
    for entry in manifest["sources"] + manifest["inputs"]:
        raw = raw_sources[entry["path"]]
        row = {"path": entry["path"], **bind(raw)}
        if "module" in entry:
            row["source_audit"] = source_audit(raw, entry["module"], available)
            available.add(entry["module"])
        rows.append(row)
    need(result["sources_before"] == rows, "recorded complete source audit before proof")
    need(result["sources_after"] == rows, "original sources unchanged after proof")
    need(result["snapshot_sources_after"] == rows, "independent fresh project sources unchanged")
    need(len(available) == SOURCE_MODULES, "all source modules form the exact pinned ordered Init-only closure")

def check_runtime(files, controller, result):
    raw = files["setup/runtime-manifest.json"]
    need(files["proof/runtime-manifest.json"] == raw, "identical full official runtime manifests")
    matches(raw, controller["runtime_manifest"], "controller runtime manifest")
    need(controller["runtime_manifest"]["path"] == "setup/runtime-manifest.json" and
         result["runtime_manifest_sha256"] == bind(raw)["sha256"], "runtime manifest path and result hash")
    runtime = strict(raw)
    for key, expected in {
        "schema_version": 1, "toolchain": "leanprover/lean4:v4.33.1",
        "compiler_commit": COMPILER_COMMIT, "release_sha256": ARCHIVE_SHA,
        "release_url": RELEASE_URL
    }.items():
        need(runtime[key] == expected, "official runtime " + key)
    need(set(runtime) == {"schema_version", "toolchain", "compiler_commit", "release_sha256",
                          "release_url", "files"}, "runtime manifest complete schema")
    entries = runtime["files"]
    need(type(entries) is list and len(entries) == 17505, "actual complete official release inventory")
    names, regular_bytes = {}, 0
    for row in entries:
        p = path_ok(row["path"])
        need(p not in names, "no duplicate runtime member: " + p)
        names[p] = row
        if row["kind"] == "file":
            need(set(row) == {"path", "kind", "bytes", "sha256"}, "runtime file row shape: " + p)
            regular_bytes += nat(row["bytes"], "runtime file size", 64)
            need(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None,
                 "runtime file SHA256: " + p)
        else:
            need(row["kind"] == "symlink" and set(row) == {"path", "kind", "target"} and
                 type(row["target"]) is str and row["target"] and "\0" not in row["target"] and
                 "\\" not in row["target"] and not PurePosixPath(row["target"]).is_absolute(),
                 "relative official runtime symlink row: " + p)
            stack = list(PurePosixPath(p).parent.parts)
            for part in PurePosixPath(row["target"]).parts:
                if part == "..":
                    need(bool(stack), "runtime symlink stays within pinned release: " + p)
                    stack.pop()
                elif part != ".":
                    stack.append(part)
            need(bool(stack), "runtime symlink resolves within release: " + p)
    need([x["path"] for x in entries] == sorted(names, key=lambda p: PurePosixPath(p).parts), "sorted complete runtime path inventory")
    need(regular_bytes == 3037354159, "actual full official runtime regular-file byte sum")
    for rel, digest in BINARY_SHA.items():
        need(names[rel]["kind"] == "file" and names[rel]["sha256"] == digest,
             "genuine official binary identity: " + rel)
    need(names["lib/lean/Init.olean"]["kind"] == "file" and names["lib/lean/Init.olean"]["bytes"] > 0,
         "genuine official Init object represented")
    checked = {
        "files_and_symlinks": len(entries), "regular_file_bytes": regular_bytes,
        "toolchain": "leanprover/lean4:v4.33.1", "compiler_commit": COMPILER_COMMIT,
        "release_sha256": ARCHIVE_SHA, "binary_sha256": BINARY_SHA, "status": "passed"}
    snapshots = [controller["runtime_before_generation"], result["runtime_before"], result["runtime_after"]]
    times = []
    for index, value in enumerate(snapshots):
        need(set(value) == set(checked) | {"checked_utc"} and
             {k: v for k, v in value.items() if k != "checked_utc"} == checked,
             "full runtime invariant snapshot " + str(index))
        times.append(utc(value["checked_utc"]))
    need(times == sorted(times), "runtime checks have before/generation/proof/after order")
    need(controller["official_archive"] == {"url": RELEASE_URL, "bytes": 570405234, "sha256": ARCHIVE_SHA},
         "actual official downloaded archive identity")
    REPORT["runtime"] = {"manifest": bind(raw), "entries": len(entries),
                          "regular_file_bytes": regular_bytes, "official_archive": controller["official_archive"],
                          "compiler_commit": COMPILER_COMMIT, "binary_sha256": BINARY_SHA,
                          "three_recorded_full_runtime_checks": snapshots,
                          "new_runtime_execution": False}

def command_receipt(files, prefix, entry, index, label, argv, cwd, environment, timeout, job):
    need(type(entry) is dict and entry["index"] == index and entry["label"] == label,
         prefix + " exact ordered command " + str(index))
    need(entry["argv"] == argv and entry["shell_display"] == shlex.join(argv),
         prefix + " exact argv: " + label)
    need(entry["cwd"] == cwd and entry["environment"] == environment,
         prefix + " exact isolated cwd and environment: " + label)
    need(entry["status"] == "passed" and type(entry["exit_code"]) is int and entry["exit_code"] == 0 and
         entry["failure_reason"] is None, prefix + " actual successful exit: " + label)
    need(entry["timeout_seconds"] == timeout and entry["rss_limit_mib"] == 3500 and
         entry["rss_sampling_seconds"] == 0.20, prefix + " resource controls: " + label)
    elapsed = number(entry["elapsed_seconds"], "command elapsed time")
    peak = nat(entry["peak_sampled_group_rss_bytes"], "peak process-group RSS", 64)
    need(elapsed <= timeout + 1 and peak <= 3500 * 1024 * 1024,
         prefix + " measured resource limits: " + label)
    start, end = utc(entry["started_utc"]), utc(entry["finished_utc"])
    need(utc(job["started_at"]) <= start <= end <= utc(job["completed_at"]),
         prefix + " actual command inside recorded job: " + label)
    pid = nat(entry["pid"], "process group leader", 64)
    need(pid > 0, prefix + " real positive command pid: " + label)
    base = f"{index:03d}-" + re.sub(r"[^A-Za-z0-9_.-]", "_", label)
    streams = {}
    for key, suffix in (("stdout", ".stdout"), ("stderr", ".stderr"), ("resources", ".resources.jsonl")):
        row = entry[key]
        need(set(row) == {"path", "bytes", "sha256"} and row["path"] == "logs/" + base + suffix,
             prefix + " exact unique raw stream path: " + label + " " + key)
        raw = files[prefix + "/" + row["path"]]
        matches(raw, row, prefix + "/" + row["path"], git=False)
        streams[key] = raw
    sample_rows = [strict(line) for line in streams["resources"].splitlines()]
    need(bool(sample_rows) and all(set(x) == {"elapsed_seconds", "rss_bytes", "pids"} for x in sample_rows),
         prefix + " complete raw resource sample schema: " + label)
    last_time, sampled_peak = -1.0, 0
    for sample in sample_rows:
        t = number(sample["elapsed_seconds"], "raw RSS sample time")
        rss = nat(sample["rss_bytes"], "raw RSS sample bytes", 64)
        need(last_time <= t <= elapsed and t <= timeout and rss <= 3500 * 1024 * 1024,
             prefix + " bounded ordered raw resource sample: " + label)
        need(type(sample["pids"]) is list and len(sample["pids"]) == len(set(sample["pids"])) and
             all(type(x) is int and x > 0 for x in sample["pids"]),
             prefix + " raw sampled process identities: " + label)
        sampled_peak = max(sampled_peak, rss)
        last_time = t
    need(sampled_peak == peak, prefix + " peak RSS independently reconstructed: " + label)
    need(all(p == pid for p in sample_rows[-1]["pids"]),
         prefix + " no surviving child in final sample: " + label)
    return streams

def command_group(files, prefix, plans, cwd, env, job):
    actual = strict(files[prefix + "/commands.json"])
    need(type(actual) is list and len(actual) == len(plans), prefix + " complete command receipt count")
    observed_paths, outputs, previous = set(), [], None
    for i, (entry, plan) in enumerate(zip(actual, plans)):
        label, argv, timeout = plan
        streams = command_receipt(files, prefix, entry, i, label, argv, cwd, env, timeout, job)
        if previous is not None:
            need(previous <= utc(entry["started_utc"]), prefix + " sequential command time order: " + label)
        previous = utc(entry["finished_utc"])
        outputs.append(streams)
        observed_paths |= {prefix + "/" + entry[k]["path"] for k in ("stdout", "stderr", "resources")}
    need({p for p in files if p.startswith(prefix + "/logs/")} == observed_paths and
         len(observed_paths) == 3 * len(plans), prefix + " exact complete raw stream inventory")
    return actual, outputs

def parse_axioms(text, targets):
    pattern = re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms", re.MULTILINE)
    values = []
    for match in pattern.finditer(text):
        name = match.group(1) or match.group(3)
        axioms = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
             "only allowed standard axioms: " + name)
        values.append({"declaration": name, "axioms": axioms})
    need([r["declaration"] for r in values] == targets, "exact ordered complete public axiom report inventory")
    need(pattern.sub("", text).strip() == "" and "sorryAx" not in text, "axiom output has no omitted diagnostics or sorryAx")
    return values

def proof_commands(files, manifest, result, controller, job):
    work = "/home/runner/work/_temp/e1052-row718-df99-" + str(RUN)
    toolchain = work + "/lean-4.33.1-linux"
    out = "/home/runner/work/math-work/math-work/result"
    control = "/home/runner/work/math-work/math-work/control"
    project = out + "/proof/project"
    need(result["source_root"] == work + "/generated-sources" and result["toolchain_root"] == toolchain,
         "actual fresh source-root and genuine runtime-root")
    basic_env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": work + "/tmp"}
    strict_lean = [toolchain + "/bin/lean", "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
    proof_env = {"PATH": toolchain + "/bin:/usr/bin:/bin", "LEAN_PATH": project,
                 "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": out + "/proof/tmp"}
    plans = [("compiler-version", [toolchain + "/bin/lean", "--version"], 30)]
    for row in manifest["sources"]:
        name, path = row["module"], row["path"]
        plans.append(("compile-" + name, strict_lean + ["-o", path[:-5] + ".olean", path], 300))
        plans.append(("kernel-" + name, [toolchain + "/bin/leanchecker", "--verbose", name], 300))
    plans.append(("compile-axiom-audit", strict_lean + ["-o", "VerificationAxiomAudit.olean", "VerificationAxiomAudit.lean"], 300))
    plans.append(("kernel-axiom-audit", [toolchain + "/bin/leanchecker", "--verbose", "VerificationAxiomAudit"], 300))
    actual, outputs = command_group(files, "proof", plans, project, proof_env, job)
    need(len(actual) == result["commands_total"] == result["commands_passed"] == PROOF_COMMANDS, "all exact actual proof commands passed")
    expected_version = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit " + COMPILER_COMMIT + ", Release)"
    need(outputs[0]["stdout"].decode().strip() == result["compiler_version"] == expected_version and
         outputs[0]["stderr"] == b"", "actual pinned compiler version raw output")
    for i, row in enumerate(manifest["sources"]):
        compile_output, kernel_output = outputs[1 + 2 * i], outputs[2 + 2 * i]
        need(compile_output["stdout"] == compile_output["stderr"] == b"",
             "strict source compiler has no diagnostics: " + row["module"])
        need(kernel_output["stderr"] == b"" and
             re.search(r"\breplaying " + re.escape(row["module"]) + r"(?:\s|$)", kernel_output["stdout"].decode()) is not None,
             "actual independent native kernel replay: " + row["module"])
    need(outputs[-2]["stderr"] == b"", "axiom audit compiler stderr empty")
    axioms = parse_axioms(outputs[-2]["stdout"].decode(), manifest["axiom_targets"])
    need(axioms == result["axiom_reports"] and len(axioms) == AXIOM_REPORTS, "all exact raw axiom diagnostics equal result rows")
    need(outputs[-1]["stderr"] == b"" and "replaying VerificationAxiomAudit" in outputs[-1]["stdout"].decode(),
         "actual independent native replay of axiom-audit module")
    audit = "".join("import " + row["module"] + "\n" for row in manifest["sources"])
    audit += "\n" + "".join("#print axioms " + name + "\n" for name in manifest["axiom_targets"])
    need(files["proof/project/VerificationAxiomAudit.lean"] == audit.encode(), "exact literal all-target axiom audit source")
    need(result["axiom_audit_source"] == {"path": "VerificationAxiomAudit.lean", **bind(audit.encode())},
         "exact audit source binding in result")
    gen_project = work + "/generation-project"
    gen_env = {"PATH": toolchain + "/bin:/usr/bin:/bin", "LEAN_PATH": gen_project,
               "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": work + "/tmp"}
    gen_plans = []
    for module in ("PureNumericDefault", "lemmas.H3ResidualF2f3.Composition", "lemmas.H3SegmentedF2f3.Adapter"):
        path = module.replace(".", "/")
        gen_plans.append(("generation-dependency-" + module, strict_lean + ["-o", path + ".olean", path + ".lean"], 300))
    gen_plans += [
        ("untrusted-full-cursor-generation", strict_lean + ["--run", "GenerateRow718.lean"], 300),
        ("emit-literal-proof-sources", ["/usr/bin/python3", "-I", control + "/" + PREFIX + "/emit.py",
                                      "--cursors", gen_project + "/row718-cursors.json",
                                      "--inputs", control + "/" + PREFIX + "/inputs",
                                      "--contract", control + "/" + PREFIX + "/Row718Contract.lean",
                                      "--output", work + "/generated-sources"], 300)]
    gen_actual, gen_out = command_group(files, "generation", gen_plans, gen_project, gen_env, job)
    need(all(x["stderr"] == b"" for x in gen_out), "all five generation commands have empty stderr")
    need(all(x["stdout"] == b"" for x in gen_out[:3]), "generation dependencies compile without diagnostics")
    cursor_data = strict(files["generation/row718-cursors.json"])
    expected_generation_lines = [
        "Generated full cursor " + str(i) + "; pending=" + str(len(cursor[0])) +
        "; code_zero=" + ("true" if cursor[1] == 0 else "false")
        for i, cursor in enumerate(cursor_data["cursors"][1:], start=1)]
    expected_generation_lines.append(f"Wrote row718-cursors.json with {SEGMENTS} full-cursor segments. Generated values remain untrusted.")
    need(gen_out[3]["stdout"].decode().splitlines() == expected_generation_lines,
         "actual untrusted generator stdout matches every complete cursor boundary")
    need(strict(gen_out[4]["stdout"]) == {
        "status": "GENERATED_UNVERIFIED", "source_commit": None,
        "source_manifest_sha256": result["source_manifest_sha256"],
        "segments": SEGMENTS, "source_modules": SOURCE_MODULES, "expected_commands": PROOF_COMMANDS,
        "named_axiom_reports": AXIOM_REPORTS, "proof_accepted": False},
        "actual emitter stdout retains unverified status and exact generated inventory")
    setup_plans = [
        ("download-official-runtime", ["/usr/bin/curl", "--fail", "--location", "--retry", "3",
                                       "--retry-max-time", "240", "--max-time", "180", "--output",
                                       work + "/lean.tar.zst", RELEASE_URL], 420),
        ("extract-official-runtime", ["/usr/bin/tar", "--zstd", "-xf", work + "/lean.tar.zst", "-C", work], 300)]
    setup_actual, setup_out = command_group(files, "setup", setup_plans, work, basic_env, job)
    need(setup_out[0]["stdout"] == b"" and setup_out[1]["stdout"] == setup_out[1]["stderr"] == b"",
         "official runtime download/extraction raw output")
    need(utc(setup_actual[-1]["finished_utc"]) <= utc(controller["runtime_before_generation"]["checked_utc"]) <=
         utc(gen_actual[0]["started_utc"]) and utc(gen_actual[-1]["finished_utc"]) <= utc(result["started_utc"]),
         "runtime setup, generation and separate proof phases have exact chronological separation")
    invocation = strict(files["verifier-execution.json"])
    expected_argv = ["/usr/bin/python3", "-I", control + "/" + PREFIX + "/ci/verify.py",
                     "--source-root", work + "/generated-sources", "--manifest", work + "/generated-sources/source-manifest.json",
                     "--manifest-sha256", result["source_manifest_sha256"], "--toolchain", toolchain,
                     "--runtime-manifest", out + "/setup/runtime-manifest.json",
                     "--runtime-manifest-sha256", result["runtime_manifest_sha256"], "--output", out + "/proof",
                     "--memory-mib", "3500", "--compile-seconds", "300", "--kernel-seconds", "300"]
    need(invocation["argv"] == expected_argv and invocation["cwd"] == work and invocation["environment"] == basic_env,
         "actual unchanged verifier isolated invocation")
    need(type(invocation["exit_code"]) is int and invocation["exit_code"] == 0 and invocation["timed_out"] is False,
         "actual verifier exit zero without timeout")
    need(utc(controller["started_utc"]) <= utc(invocation["started_utc"]) <= utc(result["started_utc"]) and
         utc(result["finished_utc"]) <= utc(invocation["finished_utc"]) <= utc(controller["finished_utc"]),
         "proof execution timestamp order inside controller")
    for name in ("stdout", "stderr"):
        need(invocation[name]["path"] == "verifier." + name, "actual verifier raw stream path " + name)
        matches(files["verifier." + name], invocation[name], "verifier invocation " + name)
    need(files["verifier.stderr"] == b"", "actual verifier stderr empty")
    stdout_lines = files["verifier.stdout"].decode().splitlines()
    need(len(stdout_lines) == len(plans) + 1 and stdout_lines[:-1] ==
         [f"[{i:03d}] {plan[0]}" for i, plan in enumerate(plans)],
         "actual verifier stdout lists every command exactly once in order")
    need(strict(stdout_lines[-1]) == {"status": "passed", "receipt": out + "/proof/result.json", "failure": None},
         "actual verifier stdout terminal receipt")
    REPORT["commands"] = {
        "proof_commands": len(actual), "generation_commands": len(gen_actual), "setup_commands": len(setup_actual),
        "total_recorded_commands": len(actual) + len(gen_actual) + len(setup_actual),
        "raw_streams": 3 * (len(actual) + len(gen_actual) + len(setup_actual)),
        "compiled_proof_modules": len(manifest["sources"]), "native_replayed_proof_modules": len(manifest["sources"]),
        "axiom_audit_compiler_and_native_pair": True, "axiom_reports": axioms,
        "peak_proof_sampled_group_rss_bytes": max(x["peak_sampled_group_rss_bytes"] for x in actual),
        "proof_command_elapsed_seconds": sum(x["elapsed_seconds"] for x in actual),
        "verifier_execution": invocation,
        "semantics": "Strict Lean compilation plus independent per-module leanchecker; no fresh transitive replay or stock checker."}
    return actual


def check_frozen_workflow_in_zip(files, meta):
    """Require the actual activation workflow in the original ZIP; no supplements."""
    data = meta["activation_workflow"]
    raw = data["content"].encode()
    need(data["sha"] == PINS[WORKFLOW_PATH]["git_blob"] and
         data["display_url"] == "https://github.com/" + REPO + "/blob/" + HEAD + "/" + WORKFLOW_PATH,
         "independent immutable activation workflow API identity")
    matches(raw, PINS[WORKFLOW_PATH], "independently retrieved activation workflow")
    p = "controls/" + WORKFLOW_PATH
    need(p in files, "original ZIP contains the required frozen workflow")
    need(files[p] == raw, "original ZIP workflow equals independently retrieved activation file")
    need(raw.count(b"include-hidden-files: true") == 1, "frozen workflow includes hidden control files")
    REPORT["supplemental_files"] = []

def object_inventory_and_checksums(files, manifest, result):
    sources = {row["path"] for row in manifest["sources"] + manifest["inputs"]}
    modules = {row["module"] for row in manifest["sources"]} | {"VerificationAxiomAudit"}
    expected_objects = {module.replace(".", "/") + ".olean" for module in modules}
    rows = result["objects"]
    need(type(rows) is list and len(rows) == NATIVE_OBJECTS and
         [row["path"] for row in rows] == sorted(expected_objects, key=lambda p: PurePosixPath(p).parts),
         "exact native object inventory including audit")
    for row in rows:
        need(set(row) == {"path", "bytes", "sha256"}, "native object row schema: " + row["path"])
        matches(files["proof/project/" + row["path"]], row, "actual native object " + row["path"], git=False)
        need(row["bytes"] > 0, "nonempty compiled native object: " + row["path"])
    all_project = {p[len("proof/project/"):] for p in files if p.startswith("proof/project/")}
    need(all_project == sources | {"VerificationAxiomAudit.lean"} | expected_objects,
         "fresh proof project contains only pinned sources, literal audit and expected native objects")
    sha_raw = files["proof/SHA256SUMS"]
    lines = sha_raw.decode().splitlines()
    entries = []
    for line in lines:
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        need(match is not None, "valid exact proof SHA256SUMS row")
        sha, name = match.groups()
        path_ok(name)
        entries.append((name, sha))
    proof_paths = {p[len("proof/"):] for p in files if p.startswith("proof/") and p != "proof/SHA256SUMS"}
    need([p for p, _ in entries] == sorted(proof_paths, key=lambda p: PurePosixPath(p).parts),
         "SHA256SUMS covers every actual proof file exactly once")
    for name, digest in entries:
        need(hashlib.sha256(files["proof/" + name]).hexdigest() == digest,
             "proof SHA256SUMS independently recomputed: " + name)
    REPORT["native_objects"] = rows
    REPORT["proof_checksum_inventory"] = {"files": len(entries), **bind(sha_raw)}

def controller_and_result(files, job):
    controller = strict(files["controller-receipt.json"])
    result = strict(files["proof/result.json"])
    for key, expected in {
        "schema_version": 1, "session_id": SESSION, "scope": SCOPE, "claim_commit": CLAIM,
        "activation_commit": HEAD, "success": True, "source_commit": None,
        "stock_checker_verdict": None, "upstream_publication": None,
        "whole_H3_proved": False, "registered_root_proved": False,
        "generated_source_status": "strictly compiled and independently replayed; not yet committed"
    }.items():
        need(type(controller[key]) is type(expected) and controller[key] == expected, "actual controller " + key)
    need("error" not in controller, "successful controller has no failure payload")
    expected_workflow = {
        "GITHUB_REPOSITORY": REPO, "GITHUB_SHA": HEAD,
        "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_EVENT_NAME": "push",
        "GITHUB_RUN_ID": str(RUN), "GITHUB_RUN_ATTEMPT": "1",
        "GITHUB_WORKFLOW_REF": REPO + "/" + WORKFLOW_PATH + "@refs/heads/" + BRANCH,
        "GITHUB_WORKFLOW_SHA": HEAD, "RUNNER_OS": "Linux", "RUNNER_ARCH": "X64"}
    need(controller["workflow"] == expected_workflow, "actual hosted controller context bound to real run")
    need(controller["resource_policy"] == {"memory_mib": 3500, "compile_seconds": 300,
                                           "kernel_seconds": 300, "job_seconds": 10200},
         "exact controller resource policy")
    need(controller["expected_counts"] == {"segments": SEGMENTS, "modules": SOURCE_MODULES, "commands": PROOF_COMMANDS,
                                           "axiom_reports": AXIOM_REPORTS, "literal_contracts": 3},
         "exact actual scope inventory")
    need(utc(job["started_at"]) <= utc(controller["started_utc"]) <= utc(controller["finished_utc"]) <= utc(job["completed_at"]),
         "controller time interval inside actual job")
    need(number(controller["elapsed_seconds"], "controller elapsed seconds") <= 10200,
         "controller completed within actual limit")
    for key, expected in {
        "schema_version": 1, "status": "passed", "session_id": SESSION, "scope": SCOPE,
        "claim_commit": CLAIM, "source_commit": None, "stock_checker_verdict": None,
        "upstream_publication": None, "memory_mib": 3500, "compile_seconds": 300,
        "kernel_seconds": 300, "commands_total": PROOF_COMMANDS, "commands_passed": PROOF_COMMANDS,
        "runner_sha256": PINS[PREFIX + "/ci/verify.py"]["sha256"],
        "kernel_replay_semantics": "A separate leanchecker --verbose process checks each newly built module; this is not --fresh transitive replay.",
        "resource_limit_semantics": "Lean heap cap plus sampled total process-group RSS; wall-clock limit enforced by process-group termination."
    }.items():
        # argparse emits floating-point timeout values in this unmodified verifier.
        need(result[key] == expected, "actual unchanged-verifier result " + key)
    need("failure" not in result, "successful verifier has no failure payload")
    need(files["proof/verify.py"] == files["controls/" + PREFIX + "/ci/verify.py"],
         "actual executed/copied verifier equals reviewed released source")
    matches(files["proof/result.json"], controller["proof_result"], "actual controller-bound proof result")
    need(controller["proof_result"]["path"] == "proof/result.json", "actual proof result path")
    matches(files["generated-sources/source-manifest.json"], controller["generated_manifest"], "actual generated source manifest")
    need(result["source_manifest_sha256"] == bind(files["generated-sources/source-manifest.json"])["sha256"],
         "actual verifier input manifest pin")
    need(controller["untrusted_generation"] == {"cursor": bind(files["generation/row718-cursors.json"]),
                                                "segments": SEGMENTS, "not_proof": True},
         "generated cursor data never accepted as proof by itself")
    retained = controller["retained_generation_data"]
    expected_retained_paths = {"generation/row718-cursors.json", "generation/row718-cursors.partial.json"}
    need(len(retained) == 2 and {r["path"] for r in retained} == expected_retained_paths,
         "actual full and partial generation data retained")
    for row in retained:
        matches(files[row["path"]], row, "retained actual cursor data")
    full = strict(files["generation/row718-cursors.json"])
    partial = strict(files["generation/row718-cursors.partial.json"])
    need(partial == {**full, "fully_terminated": False}, "last partial cursor is identical except honest pending flag")
    initial = strict(files["workflow-initial.json"])
    need(initial == {
        "schema_version": 1, "session_id": SESSION, "scope": SCOPE, "success": False,
        "error": "The proof gate has not completed.",
        "workflow": {key: expected_workflow[key] for key in
                     ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_REF")}},
        "initial pending receipt retained without promoting its status")
    REPORT["controller_receipt"] = bind(files["controller-receipt.json"])
    REPORT["proof_result"] = bind(files["proof/result.json"])
    return controller, result

def exact_result_inventory(files, manifest, result):
    expected = {
        "controller-receipt.json", "workflow-initial.json", "export-manifest.json",
        "verifier-execution.json", "verifier.stdout", "verifier.stderr",
        "setup/commands.json", "setup/runtime-manifest.json", "generation/commands.json",
        "generation/row718-cursors.json", "generation/row718-cursors.partial.json",
        "generated-sources/source-manifest.json", "generated-sources/source-manifest.sha256",
        "generated-sources/generation-binding.json",
        "proof/commands.json", "proof/result.json", "proof/verify.py",
        "proof/source-manifest.json", "proof/runtime-manifest.json", "proof/SHA256SUMS",
        "proof/project/VerificationAxiomAudit.lean"
    }
    expected |= {"controls/" + path for path in PINS}
    for row in manifest["sources"] + manifest["inputs"]:
        expected.add("generated-sources/" + row["path"])
        expected.add("proof/project/" + row["path"])
    expected |= {"proof/project/" + row["path"] for row in result["objects"]}
    for prefix in ("setup", "generation", "proof"):
        for entry in strict(files[prefix + "/commands.json"]):
            for key in ("stdout", "stderr", "resources"):
                expected.add(prefix + "/" + entry[key]["path"])
    need(set(files) == expected, "entire logical result inventory has no missing or unrecognized files")
    REPORT["logical_result_files"] = len(expected)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", type=Path, required=True)
    parser.add_argument("--metadata", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if BINDING_STATUS != "BOUND_ACTUAL_COMPLETED_ARTIFACT":
        raise SystemExit("UNBOUND row718 reader: genuine completed run/artifact binding is required.")
    if not (all(type(value) is int and value > 0 for value in (RUN, JOB, WORKFLOW_ID, ARTIFACT, ZIP_BYTES)) and
            all(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value) for value in (HEAD, TREE, PARENT)) and
            all(type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value) for value in (ZIP_SHA, META_SHA)) and
            type(SEGMENTS) is int and 26 <= SEGMENTS <= 64):
        raise SystemExit("Incomplete actual row718 run, artifact, digest or segment identity.")
    # Reject output reuse before touching any input or making acceptance claims.
    if args.output.exists():
        raise SystemExit("Refusing to overwrite authentication output: " + str(args.output))
    args.output.mkdir(parents=True)
    try:
        metadata_raw = read_regular(args.metadata)
        REPORT["metadata"] = bind(metadata_raw)
        meta, job = check_metadata(metadata_raw)
        files = load_zip(args.artifact)
        check_frozen_workflow_in_zip(files, meta)
        export_inventory(files)
        controller, result = controller_and_result(files, job)
        check_controls(files, controller)
        data, literals = full_cursor_input(files)
        manifest, raw_sources = expected_sources(files, data, literals)
        source_invariants(manifest, raw_sources, result)
        check_runtime(files, controller, result)
        proof_commands(files, manifest, result, controller, job)
        object_inventory_and_checksums(files, manifest, result)
        exact_result_inventory(files, manifest, result)
        need(controller["expected_counts"]["literal_contracts"] == 3 and
             manifest["contract_module"] == "review.Row718Contract", "exact original triple is the only accepted scope")
        REPORT["authentication_passed"] = True
        REPORT["row718_triple_accepted"] = True
        REPORT["limitations"] = [
            "Actual job-log export frames and their end marker are outside this artifact authentication.",
            "The complete public text export inventory and every required control file are authenticated from the original ZIP; no missing-file supplement is allowed.",
            "Runtime and proof execution are authenticated from the frozen hosted gate and its raw evidence; this reader executes no Lean or artifact code.",
            "Generated sources were uncommitted during this run; source_commit remains null.",
            "No whole-H3, registered-root, stock-checker, fresh-transitive-replay, upstream publication, or merge verdict is produced."
        ]
    except BaseException as error:
        REPORT["authentication_passed"] = False
        REPORT["row718_triple_accepted"] = False
        REPORT["error"] = {"type": type(error).__name__, "message": str(error)}
        (args.output / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
    finally:
        import gzip
        check_raw = encoded(CHECKS)
        check_gzip = gzip.compress(check_raw, mtime=0)
        (args.output / "checks.json.gz").write_bytes(check_gzip)
        REPORT["checks"] = {"total": len(CHECKS), "passed": sum(x["passed"] for x in CHECKS),
                            "failed": [x for x in CHECKS if not x["passed"]],
                            "compressed_full_check_log": bind(check_gzip),
                            "uncompressed_full_check_log": bind(check_raw)}
        REPORT["reader"] = bind(Path(__file__).read_bytes())
        REPORT.setdefault("metadata", None)
        REPORT["finished_utc"] = datetime.now(timezone.utc).isoformat()
        report = encoded(REPORT)
        (args.output / "authentication.json").write_bytes(report)
        print(json.dumps({"authentication_passed": REPORT["authentication_passed"],
                          "row718_triple_accepted": REPORT["row718_triple_accepted"],
                          "checks": REPORT["checks"]["total"],
                          "failures": len(REPORT["checks"]["failed"]),
                          "error": REPORT.get("error"), "report": bind(report)}, sort_keys=True))
    return 0 if REPORT["authentication_passed"] else 1

if __name__ == "__main__":
    sys.exit(main())
