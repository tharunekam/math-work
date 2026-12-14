#!/usr/bin/env python3
"""Independently authenticate exact row764 hosted evidence without executing it.

Only standard-library parsers and read-only git subprocesses are used.
No Lean, archived Python, shell, or other artifact program is executed.
A successful result authenticates the source-bound hosted transcript and
native payloads; it is not a fresh kernel execution or a whole-H3 verdict.
"""
from __future__ import annotations
import argparse, gzip, hashlib, io, json, math, re, shlex, subprocess, sys, tarfile
from datetime import datetime
from pathlib import Path, PurePosixPath

SESSION = "sess-20261214-0607-026b"
CLAIM = '733a8feb231069906739533002955426888c8450'
ORIGINAL = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
BASELINE = "15c2c23fd3b58a16336318e5bed431d5fd5975e6"
PACKET = "verification/erdos1052/session-026b/row764"
PROOF = "lemmas/E1052Session026b/Row764/"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RUNTIME = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
VERIFY = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
BUILDER = 'f39c35558465761f4e77d2a3586fd8be5c6e81e83af4b998b20fd7acb630e6c7'
ORCHESTRATOR = 'a3af1f011e88c03d53b69361f0d4cac40bea3b2d1761747f2ef101cf3e9a91cd'
WORKFLOW = '1243b9f59bf698b9965222a6686dc1d9fc35eef8c841ab5d179c543d32d8a4a8'
SETUP = "378ab4eeb97e49ef259938f07ba5fbff0dbbbd5b6db274d1e874ded2b81b8769"
PUBLISHER = '07e1617b713f9a1311534fa8e9df7ea5ba79459d65389396b36df2220a9db244'
SERIALIZER_BLOB = "be31567876a7965f01e6ff17f19709298b70caa8"
SERIALIZER_SHA256 = "a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d"
PACKED_WORD = int('0x1da3fb6b80f1effaf57449d6b40007f5ebb6f5ed7ad7f5ddf576b07adbaef41d76bfeb1dd6fbfbd6ef538e383eadafbbfd40007fdaba003af5ba3a3a3eaeb6f5adededefd75bdef57ed6ebbfabb776febfadfff7b407daeb6f56daeadb7d75d75beaeed1d6d18e0f5dd6b503ed6f5bd0eadfbf7ed7fffd5aeedf58f7ed6fbfafedde3d01ac7689d126d7fffd5b7603adf5777a0edbfffeafafeddeedef7d5a3b41eaf1edeae8df56f6beff5b1dd7a9eff4f7ec7bf7eff7faffffbfffeaeb6bedbbdb6b5b33', 16)
FIXED = {'PureNumericDefault.lean': {'bytes': 350975, 'sha256': 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'git_blob': '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'}, 'lemmas/H3ResidualF2f3/Composition.lean': {'bytes': 10183, 'sha256': 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', 'git_blob': '99f5e92b51879b5abea45d88790fe29eb2442891'}, 'lemmas/H3SegmentedF2f3/Adapter.lean': {'bytes': 3935, 'sha256': '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'git_blob': 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'}, 'ExpectedTypes764.lean': {'bytes': 2167, 'sha256': 'fa9abded2a57d4c0fc911c197681f4d76decd691c2a6f6277cc89d24fedf7270', 'git_blob': '99422c57658a66d243e3f4a1297677814b22a683'}, 'original/CellOrdinary14653.lean': {'bytes': 1378, 'sha256': '21548a09dfd51e813528f7508fea0256240ce71b7087278d3e3738e892b02a35', 'git_blob': '7193c9368ea66861e579c984a71e0a813ddfd8ad'}}
MODULES = ['PureNumericDefault', 'lemmas.H3ResidualF2f3.Composition', 'lemmas.H3SegmentedF2f3.Adapter']
TARGETS = ['H3ResidualF2f3.residual_singleton', 'H3ResidualF2f3.child_splice', 'H3ResidualF2f3.decode_succ', 'H3ResidualF2f3.advance_preserves_residual', 'H3ResidualF2f3.compose_segments', 'H3ResidualF2f3.decode_of_advance', 'H3ResidualF2f3.decode_of_segment_and_residual', 'H3ResidualF2f3.run_of_residual', 'H3ResidualF2f3.run_of_advance', 'H3ResidualF2f3.test_of_residual', 'H3ResidualF2f3.test_of_advance', 'H3SegmentedF2f3.cachedAdvance_eq', 'H3SegmentedF2f3.checkSegment_sound', 'H3SegmentedF2f3.checkSegment_preserves_residual']
GENERATED = []
DEPENDENCIES = MODULES.copy()
BASE_TARGETS = TARGETS.copy()
SEGMENTS = None
BINARY = {"bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
GENERATOR_SHA256 = '0de08905ac44bbec2b082a218cd8c7eb5beb189691a428329f1d87e3a06548d2'
EMITTER_SHA256 = 'be59d5e276acd5f7c0bdb6c6b456a35adef74499f15e383a3ad8aeffdf7b0c9d'
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def binding(raw):
    return {"bytes": len(raw), "sha256": digest(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def unique_json(raw):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, "duplicate JSON key: " + key)
            value[key] = item
        return value
    return json.loads(raw, object_pairs_hook=pairs)


def relative(name):
    need(type(name) is str and name and "\\" not in name, "invalid archive path")
    path = PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and
         str(path) == name and not any(ord(c) < 32 for c in name),
         "noncanonical or unsafe archive path: " + repr(name))
    return name


def natural(value):
    need(type(value) is int and value >= 0, "non-natural numeric field")


def finite(value):
    need(type(value) in (int, float) and math.isfinite(value) and value >= 0,
         "invalid finite nonnegative number")
    return value


def stamp(value):
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    need(parsed.tzinfo is not None, "timestamp lacks timezone")
    return parsed


class Packet:
    def __init__(self, raw):
        self.raw = raw
        self.files = {}
        self.directories = set()
        decoded = []
        total = 0
        # Reading to EOF checks every gzip CRC/trailer, including concatenated streams.
        with gzip.GzipFile(fileobj=io.BytesIO(raw), mode="rb") as zipped:
            while True:
                chunk = zipped.read(1024 * 1024)
                if not chunk:
                    break
                total += len(chunk)
                need(total <= 512 * 1024 * 1024, "uncompressed archive exceeds512MiB")
                decoded.append(chunk)
        plain = b"".join(decoded)
        end = 0
        seen = set()
        with tarfile.open(fileobj=io.BytesIO(plain), mode="r:") as archive:
            for item in archive:
                name = relative(item.name)
                need(name not in seen, "duplicate tar member: " + name)
                seen.add(name)
                need(len(seen) <= 3000, "too many archive members")
                need(item.isdir() or item.isfile(), "link/device/special tar member: " + name)
                if item.isdir():
                    self.directories.add(name)
                else:
                    need(0 <= item.size <= 100 * 1024 * 1024, "oversized tar member: " + name)
                    stream = archive.extractfile(item)
                    need(stream is not None, "missing tar payload: " + name)
                    value = stream.read()
                    need(len(value) == item.size, "truncated tar member: " + name)
                    self.files[name] = value
                end = max(end, item.offset_data + ((item.size + 511) // 512) * 512)
        need(plain[end:] and not any(plain[end:]), "nonzero trailing tar payload or missing end padding")
        self.member_count = len(seen)
        self.uncompressed_bytes = len(plain)

    def get(self, name):
        need(name in self.files, "missing archived file: " + name)
        return self.files[name]

    def json(self, name):
        return unique_json(self.get(name))

    def index(self, prefix):
        declared = {}
        for line in self.get(prefix + "/SHA256SUMS").decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            need(match is not None, "invalid evidence index line")
            rel = relative(match[2])
            need(rel not in declared, "duplicate evidence-index member")
            declared[rel] = match[1]
        actual = {name[len(prefix)+1:]: raw for name, raw in self.files.items()
                  if name.startswith(prefix + "/") and PurePosixPath(name).name != "SHA256SUMS"}
        need(set(actual) == set(declared), "evidence-index inventory mismatch: " + prefix)
        for name, raw in actual.items():
            need(digest(raw) == declared[name], "evidence-index digest mismatch: " + name)
        return len(actual)


def git(repository, *args):
    done = subprocess.run(["git", "-C", str(repository), *args],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    need(done.returncode == 0 and done.stderr == b"", "read-only Git command failed: " + repr(args))
    return done.stdout


def repo_path(path):
    fixed = {
        "PureNumericDefault.lean": "inputs/PureNumericDefault.lean",
        "lemmas/H3ResidualF2f3/Composition.lean": "inputs/Composition.lean",
        "lemmas/H3SegmentedF2f3/Adapter.lean": "inputs/Adapter.lean",
        "ExpectedTypes764.lean": "review/ExpectedTypes764.lean",
        "original/CellOrdinary14653.lean": "inputs/CellOrdinary14653.lean",
    }
    return PACKET + "/" + fixed[path] if path in fixed else path


def runtime_manifest(packet):
    raw = packet.get("evidence/runtime-manifest.json")
    need(digest(raw) == RUNTIME, "untrusted runtime manifest bytes")
    runtime = unique_json(raw)
    need(runtime["schema_version"] == 1 and runtime["toolchain"] == "leanprover/lean4:v4.33.1" and
         runtime["compiler_commit"] == COMPILER and runtime["release_sha256"] == RELEASE and
         runtime["release_url"] == "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst",
         "runtime metadata differs")
    entries = runtime["files"]
    paths = [relative(row["path"]) for row in entries]
    need(len(paths) == len(set(paths)) and "lib/lean/Init.olean" in paths, "invalid runtime inventory")
    rows = {row["path"]: row for row in entries}
    for path, expected in BINARY.items():
        need(rows[path]["kind"] == "file" and rows[path]["sha256"] == expected,
             "runtime executable pin differs")
    regular_bytes = sum(row["bytes"] for row in entries if row["kind"] == "file")
    for name in ["generation-evidence/runtime-manifest.json", "runtime-setup/runtime/runtime-manifest.json"]:
        need(packet.get(name) == raw, "runtime manifest copies differ")
    return len(entries), regular_bytes


def runtime_check(row, count, total):
    need(row["status"] == "passed" and row["files_and_symlinks"] == count and
         row["regular_file_bytes"] == total and row["toolchain"] == "leanprover/lean4:v4.33.1" and
         row["compiler_commit"] == COMPILER and row["release_sha256"] == RELEASE and
         row["binary_sha256"] == BINARY, "runtime before/after attestation differs")
    stamp(row["checked_utc"])


def native_header(raw):
    # Exact packed header from official Lean compiler source pinned below.
    need(len(raw) > 88 and raw[:5] == b"olean" and raw[5] == 2 and raw[6] in (0, 1),
         "native object header is not ordinary v2 olean")
    need(raw[7:40] == b"4.33.1" + b"\0" * 27 and raw[40:80] == COMPILER.encode(),
         "native object toolchain/version differs")
    address = int.from_bytes(raw[80:88], "little")
    need(address != 0 and address % 8 == 0, "invalid serialized base address")
    return {"version": 2, "flags": raw[6], "compiler_commit": COMPILER, "bytes": len(raw)}


def lean_code(raw):
    text = raw.decode("utf-8")
    result = list(text)
    index, depth, string, line = 0, 0, False, False
    while index < len(text):
        pair, char = text[index:index+2], text[index]
        if line:
            if char == "\n":
                line = False
            else:
                result[index] = " "
        elif depth:
            if pair in ("/-", "-/"):
                result[index:index+2] = "  "
                depth += 1 if pair == "/-" else -1
                index += 1
            elif char != "\n":
                result[index] = " "
        elif string:
            if char == "\\" and index + 1 < len(text):
                result[index:index+2] = "  "
                index += 1
            else:
                if char == '"':
                    string = False
                if char != "\n":
                    result[index] = " "
        elif pair == "--":
            result[index:index+2] = "  "
            line = True
            index += 1
        elif pair == "/-":
            result[index:index+2] = "  "
            depth = 1
            index += 1
        elif char == '"':
            result[index] = " "
            string = True
        index += 1
    need(not depth and not string, "unterminated Lean comment/string")
    return "".join(result)


def source_audit(raw, module, available):
    code = lean_code(raw)
    need(re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b", code) is None,
         "unapproved Lean proof mechanism")
    need(re.search(r"(?m)^\s*(?:#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)", code) is None,
         "unexpected executable Lean command")
    need(re.search(r"(?m)^\s*module\b", code) is None, "unexpected split-object module header")
    for name, value in re.findall(r"\bset_option\s+(warningAsError|Elab\.async)\s+(\S+)", code):
        need((name, value) in {("warningAsError", "true"), ("Elab.async", "false")},
             "strict compiler option overridden")
    imports = []
    for line in code.splitlines():
        match = re.fullmatch(r"\s*import\s+(.+?)\s*", line)
        if match:
            for name in match[1].split():
                need(name == "Init" or name.startswith("Init.") or name in available,
                     "unbound or out-of-order import: " + name)
                imports.append(name)
    need(imports, "source has no explicit import")
    return {"module": module, "imports": imports, "disallowed_tokens": [],
            "strict_options_preserved": True}


def authenticate_sources(packet, args, result):
    manifest_raw = packet.get("evidence/source-manifest.json")
    manifest = unique_json(manifest_raw)
    need(packet.get("source-manifest.json") == manifest_raw, "source manifest copies differ")
    need(result["source_manifest_sha256"] == digest(manifest_raw), "source manifest digest differs")
    need(manifest["schema_version"] == 1 and manifest["session_id"] == SESSION and
         manifest["claim_commit"] == CLAIM and manifest["source_commit"] == args.source_commit and
         manifest["original_source_commit"] == ORIGINAL and
         manifest["accepted_dependency_baseline_commit"] == BASELINE and
         manifest["contract_module"] == "ExpectedTypes764", "manifest scope/identity differs")
    need(manifest["scope"] == (
        "Original E1052 H3 packet row 764 only: ordinary mode, table index 440, "
        "base 14653, exponent 53, unchanged literal position/accepted/closed "
        "theorem triple. No whole-H3, stock-checker, publication, or merge verdict."),
        "unexpected theorem scope")
    need([entry["module"] for entry in manifest["sources"]] == MODULES and
         manifest["axiom_targets"] == TARGETS, "wrong exact module/theorem inventory")
    need(manifest["expected_counts"] == {
        "source_modules": SEGMENTS + 6, "candidate_modules": SEGMENTS + 2, "segments": SEGMENTS, "segment_fuel": 32,
        "encoded_actions": 1119, "cursors": SEGMENTS + 1, "literal_contracts": 3,
        "named_axiom_reports": SEGMENTS + 23, "canonical_commands": 2 * SEGMENTS + 15}, "wrong manifest dimensions")
    need(len(manifest["inputs"]) == 1 and
         manifest["inputs"][0]["path"] == "original/CellOrdinary14653.lean",
         "original target input differs")
    entries = manifest["sources"] + manifest["inputs"]
    expected_paths = [module.replace(".", "/") + ".lean" for module in MODULES] + [
        "original/CellOrdinary14653.lean"]
    need([entry["path"] for entry in entries] == expected_paths, "source path/order differs")
    available, computed = set(), []
    for entry in entries:
        path = relative(entry["path"])
        raw = packet.get("source/" + path)
        need(packet.get("evidence/project/" + path) == raw, "canonical source snapshot differs")
        actual = binding(raw)
        need(all(entry[key] == value for key, value in actual.items()), "source binding differs: " + path)
        if path in FIXED:
            need(actual == FIXED[path], "immutable source/contract pin differs: " + path)
        remote = repo_path(path)
        need(entry["source_commit"] == args.source_commit and
             entry["repository"] == "tharunekam/math-work" and entry["repository_path"] == remote,
             "source origin differs")
        need(git(args.repository, "show", args.source_commit + ":" + remote) == raw,
             "source bytes differ from the exact pushed candidate commit: " + path)
        row = {"path": path, **actual}
        if "module" in entry:
            module = entry["module"]
            need(path == module.replace(".", "/") + ".lean", "module/path mismatch")
            row["source_audit"] = source_audit(raw, module, available)
            available.add(module)
        computed.append(row)
    for prefix in ("source/", "evidence/project/"):
        actual = {name[len(prefix):] for name in packet.files
                  if name.startswith(prefix) and name.endswith(".lean")}
        allowed = set(expected_paths)
        if prefix == "evidence/project/" and "evidence/project/VerificationAxiomAudit.lean" in packet.files:
            allowed.add("VerificationAxiomAudit.lean")
        need(actual == allowed, "unexpected literal source inventory: " + prefix)
    need(result["sources_before"] == computed, "initial source attestations differ")
    if result["status"] == "passed":
        need(result["sources_after"] == computed and result["snapshot_sources_after"] == computed,
             "final source attestations differ")
    original = packet.get("source/original/CellOrdinary14653.lean").decode()
    contract = packet.get("source/ExpectedTypes764.lean").decode()
    word = "0x" + format(PACKED_WORD, "x")
    need(re.findall(r"0x[0-9a-f]+", original) == [word, word] and
         re.findall(r"0x[0-9a-f]+", contract) == [word, word], "literal original contract word differs")
    need("WitegRejectedCover.ordinaryRows[440]? = some 14653" in contract and
         "WitegNumericInstructions.ordinaryCells[440]?" in contract and
         "WitegNumericInstructions.test WitegForest.Mode.ordinary 14653" in contract and
         "(WitegForest.searchMode 14653 53 WitegForest.Mode.ordinary).unresolved = 0" in contract,
         "independent exact original contract differs")
    built = packet.json("manifest-build.json")
    need(built["status"] == "SOURCE_BOUND_ONLY_NATIVE_PROOF_GATES_PENDING" and
         built["source_commit"] == args.source_commit and built["modules"] == SEGMENTS + 6 and
         built["axiom_reports"] == SEGMENTS + 23 and built["canonical_commands"] == 2 * SEGMENTS + 15 and
         all(built[key] == value for key, value in binding(manifest_raw).items()),
         "actual source-binding preflight receipt differs")
    return manifest, computed


def cursor_data(raw):
    data = unique_json(raw)
    need(set(data) == {"schema_version", "session_id", "row", "w", "e", "mode", "position", "packed",
                      "cutoff", "encoded_actions", "chunk_fuel", "max_segments",
                      "segments", "fully_terminated", "cursors"}, "cursor JSON fields differ")
    need(data["session_id"] == SESSION and
         (data["row"], data["w"], data["e"], data["mode"], data["position"]) ==
         (764, 14653, 53, "ordinary", 440) and data["packed"] == PACKED_WORD and
         data["cutoff"] == 2 ** 51 and PACKED_WORD % 128 == 51 and
         data["encoded_actions"] == 1119 and data["chunk_fuel"] == 32, "cursor row identity differs")
    word, digits = PACKED_WORD >> 7, []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    need(len(digits) == 1119 and {str(n): digits.count(n) for n in (0, 1, 8)} ==
         {"0": 78, "1": 369, "8": 672}, "original instruction expansion differs")
    code = 0
    for digit in reversed(digits):
        code = digit + 9 * code
    need(data["schema_version"] == 1 and data["max_segments"] == 64 and
         data["fully_terminated"] is True, "bounded completed full-cursor trace required")
    segments = data["segments"]
    need(type(segments) is int and 35 <= segments <= 64, "invalid observed segment count")
    cursors = data["cursors"]
    need(type(cursors) is list and len(cursors) == segments + 1, "wrong complete cursor count")
    for index, cursor in enumerate(cursors):
        need(type(cursor) is list and len(cursor) == 2 and type(cursor[0]) is list,
             "invalid full cursor")
        natural(cursor[1])
        need(cursor[1] == code // (9 ** min(32 * index, 1119)), "wrong original instruction suffix")
        need(index == segments or cursor[0], "early empty full cursor")
        for item in cursor[0]:
            need(type(item) is list and len(item) == 2, "invalid pending work item")
            natural(item[0])
            if item[1] is not None:
                state = item[1]
                need(type(state) is dict and set(state) == {"lower", "tags", "ratio"} and
                     type(state["tags"]) is list and type(state["ratio"]) is list and
                     len(state["ratio"]) == 2, "incomplete pending state")
                natural(state["lower"])
                for number in state["tags"] + state["ratio"]:
                    natural(number)
    need(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code] and
         cursors[-1] == [[], 0], "original initial/terminal cursor differs")
    return data


def bind_observed_plan(packet, args):
    """Freeze the exact observed count from committed, independently parsed data.

    This only binds the native plan. Every generated source and each real
    compiler/kernel/axiom receipt is still checked by the preserved reader.
    No generator or other archived program is executed.
    """
    global SEGMENTS, MODULES, TARGETS, GENERATED
    raw = packet.get("generation/row764-cursors.json")
    data = cursor_data(raw)
    need(git(args.repository, "show", args.source_commit + ":" + PACKET +
             "/generation/row764-cursors.json") == raw,
         "observed full-cursor trace differs from the immutable candidate commit")
    SEGMENTS = data["segments"]
    MODULES = DEPENDENCIES + ["lemmas.E1052Session026b.Row764.Cursors"] + [
        "lemmas.E1052Session026b.Row764.Segment%02d" % i for i in range(SEGMENTS)] + [
        "lemmas.E1052Session026b.Row764.Final", "ExpectedTypes764"]
    TARGETS = BASE_TARGETS + ["E1052Session026b.Row764.initial", "E1052Session026b.Row764.cutoff_exact"] + [
        "E1052Session026b.Row764.segment%02d" % i for i in range(SEGMENTS)] + [
        "E1052Session026b.Row764." + name for name in ("residual_closed", "position", "accepted", "closed")] + [
        "ExpectedTypes764." + name for name in ("position_exact", "accepted_exact", "closed_exact")]
    GENERATED = MODULES[3:-1]
    need(len(MODULES) == SEGMENTS + 6 and len(TARGETS) == SEGMENTS + 23 and
         len(GENERATED) == SEGMENTS + 2, "observed complete native plan count differs")
    return {"segments": SEGMENTS, "trace": binding(raw), "source_commit": args.source_commit,
            "module_count": len(MODULES), "named_axiom_report_count": len(TARGETS),
            "canonical_command_count": 2 * SEGMENTS + 15,
            "native_object_count": SEGMENTS + 7,
            "proof_accepted_by_trace_alone": False}


def command_receipts(packet, prefix, commands, expected, environment, job_lines, full):
    need(type(commands) is list and len(commands) <= len(expected), "command inventory exceeds plan")
    need(not full or len(commands) == len(expected), "native command inventory is incomplete")
    maxima, prior_finish = [], None
    for index, entry in enumerate(commands):
        label, argv, cwd, timeout = expected[index]
        need(entry["index"] == index and entry["label"] == label and entry["argv"] == argv and
             entry["shell_display"] == shlex.join(argv) and entry["cwd"] == cwd and
             entry["environment"] == environment and entry["rss_limit_mib"] == 3500 and
             entry["rss_sampling_seconds"] == 0.20, "recorded command differs from exact plan")
        actual_timeout = finite(entry["timeout_seconds"])
        need(actual_timeout == timeout if timeout is not None else 0 < actual_timeout <= 300,
             "command timeout differs")
        need(entry["status"] in ("passed", "failed"), "unfinished command receipt")
        need(entry["status"] == "passed" or index == len(commands) - 1,
             "failed command is not the terminal prefix")
        need(not full or entry["status"] == "passed", "complete native gate contains failure")
        natural(entry["pid"])
        need(entry["pid"] > 0 and type(entry["exit_code"]) is int, "invalid process identity/exit")
        start, finish = stamp(entry["started_utc"]), stamp(entry["finished_utc"])
        need(finish >= start and (prior_finish is None or start >= prior_finish),
             "command timestamps are unordered")
        prior_finish = finish
        elapsed = finite(entry["elapsed_seconds"])
        need(abs((finish - start).total_seconds() - elapsed) < 10, "wall-clock/elapsed receipt differs")
        base = "%03d-%s" % (index, re.sub(r"[^A-Za-z0-9_.-]", "_", label))
        streams = {}
        for stream, suffix in (("stdout", ".stdout"), ("stderr", ".stderr"), ("resources", ".resources.jsonl")):
            item = entry[stream]
            rel = "logs/" + base + suffix
            need(item["path"] == rel, "noncanonical raw-stream path")
            raw = packet.get(prefix + "/" + rel)
            need(item["bytes"] == len(raw) and item["sha256"] == digest(raw), "raw stream binding differs")
            streams[stream] = raw
        samples = [unique_json(line) for line in streams["resources"].splitlines()]
        need(samples, "empty process-resource samples")
        peak, previous = 0, -1
        for sample in samples:
            value = finite(sample["elapsed_seconds"])
            need(value >= previous and value <= elapsed + 0.1, "resource sample time differs")
            previous = value
            natural(sample["rss_bytes"])
            need(type(sample["pids"]) is list and len(sample["pids"]) == len(set(sample["pids"])) and
                 all(type(pid) is int and pid > 0 for pid in sample["pids"]), "invalid process-group sample")
            peak = max(peak, sample["rss_bytes"])
        need(peak == entry["peak_sampled_group_rss_bytes"], "sampled peak resource summary differs")
        if entry["status"] == "passed":
            need(entry["exit_code"] == 0 and entry["failure_reason"] is None and
                 peak <= 3500 * 1024 * 1024 and previous <= actual_timeout,
                 "passed command has nonzero exit/resource failure")
            need(streams["stderr"] == b"", "passed command produced stderr")
        else:
            need(entry["exit_code"] != 0 or entry["failure_reason"] is not None,
                 "failed command has no failed exit or termination reason")
        label_line = "[%03d] %s" % (index, label)
        need(sum(line.endswith(label_line) for line in job_lines) == 1,
             "actual GitHub job log lacks exactly one command label: " + label_line)
        maxima.append({"label": label, "peak_rss_bytes": peak, "elapsed_seconds": elapsed,
                       "status": entry["status"], "stdout": streams["stdout"].decode("utf-8"),
                       "stderr": streams["stderr"].decode("utf-8")})
    return maxima


def generation(packet, args, result, runtime_count, runtime_bytes, job_lines):
    report = packet.json("generation-evidence/generation-result.json")
    need(report["row"] == 764, "generation receipt identifies a different original row")
    need(report["status"] == "GENERATED_UNVERIFIED_CANDIDATE" and
         report["proof_accepted"] is False and report["root_proved"] is False and
         report["stock_checker_verdict"] is None and report["session_id"] == SESSION and
         report["claim_commit"] == CLAIM and report["source_commit"] == args.workflow_commit and
         report["original_source_commit"] == ORIGINAL and report["runtime_manifest_sha256"] == RUNTIME,
         "untrusted generation receipt scope/identity differs")
    need(report["canonical_fresh_gate_required_after_source_checkpoint"] is True,
         "generation falsely claims proof acceptance")
    need(report["orchestrator"]["sha256"] == ORCHESTRATOR, "orchestrator digest differs")
    runtime_check(report["runtime_before"], runtime_count, runtime_bytes)
    runtime_check(report["runtime_after"], runtime_count, runtime_bytes)
    need(digest(packet.get("generation-evidence/verify.py")) == VERIFY, "generation helper differs")
    root = result["source_root"][:-len("/source")]
    runtime = result["toolchain_root"]
    stage, cwd, evidence = root + "/source", root + "/generation", root + "/generation-evidence"
    lean = runtime + "/bin/lean"
    strict = [lean, "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
    environment = {"PATH": runtime + "/bin:/usr/bin:/bin", "LEAN_PATH": stage,
                   "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": evidence + "/tmp"}
    commands = packet.json("generation-evidence/commands.json")
    need(len(commands) == 6 and report["commands_total"] == 6 and report["commands_passed"] == 6,
         "generation command count differs")
    checkout_argv = commands[0]["argv"]
    need(len(checkout_argv) == 5 and checkout_argv[:2] == ["git", "-C"] and
         checkout_argv[2].endswith("/packet/" + PACKET) and
         checkout_argv[3:] == ["rev-parse", "HEAD"], "generation checkout command differs")
    expected = [("input-checkout", checkout_argv, stage, None)]
    for module in MODULES[:3]:
        path = module.replace(".", "/") + ".lean"
        expected.append(("prepare-" + module, strict + ["-o", path[:-5] + ".olean", path], stage, None))
    expected.append(("generate-untrusted-cursors", strict + ["--run", "GenerateRow764.lean"], cwd, None))
    python = commands[5]["argv"][0]
    need(PurePosixPath(python).is_absolute() and PurePosixPath(python).name.startswith("python"),
         "unexpected emitter interpreter")
    expected.append(("emit-candidate-sources", [python, "-I", "generate_modules.py"], cwd, None))
    receipts = command_receipts(packet, "generation-evidence", commands, expected, environment, job_lines, True)
    need(receipts[0]["stdout"].strip() == args.workflow_commit and
         all(row["stdout"] == "" for row in receipts[1:4]), "preparation stdout differs")
    data = cursor_data(packet.get("generation/row764-cursors.json"))
    need(report["cursor_json"] == binding(packet.get("generation/row764-cursors.json")),
         "cursor JSON binding differs")
    emitted = packet.json("generation/row764-generated-manifest.json")
    need(report["generated_manifest"] == binding(packet.get("generation/row764-generated-manifest.json")),
         "generated manifest binding differs")
    need(emitted["session_id"] == SESSION and emitted["original_manifest_index"] == 764 and
         emitted["original_position"] == 440 and emitted["original_source_sha256"] ==
         FIXED["original/CellOrdinary14653.lean"]["sha256"] and emitted["exact_actions"] == 1119 and
         emitted["action_counts"] == {"0": 78, "1": 369, "8": 672} and emitted["segment_fuel"] == 32 and
         emitted["segments"] == SEGMENTS and emitted["pending_counts"] == [len(c[0]) for c in data["cursors"]],
         "emitter dimensions differ")
    paths = ["source/" + module.replace(".", "/") + ".lean" for module in GENERATED]
    need([entry["path"] for entry in emitted["files"]] == paths, "emitter source inventory differs")
    for entry in emitted["files"]:
        need(entry["sha256"] == digest(packet.get(entry["path"])), "emitter source hash differs")
    need(digest(packet.get("generation/GenerateRow764.lean")) == GENERATOR_SHA256 and
         digest(packet.get("generation/generate_modules.py")) == EMITTER_SHA256 and
         binding(packet.get("generation/original-CellOrdinary14653.lean")) ==
         FIXED["original/CellOrdinary14653.lean"], "generation input bytes differ")
    for entry in report["inputs"]:
        need(binding(packet.get(entry["work_path"])) ==
             {key: entry[key] for key in ("bytes", "sha256", "git_blob")}, "generation input attestation differs")
    need(len(report["inputs"]) == 7, "generation input count differs")
    for entry in report["generated_sources"]:
        raw = packet.get("source/" + entry["path"])
        need(entry["module"].replace(".", "/") + ".lean" == entry["path"] and
             all(entry[key] == value for key, value in binding(raw).items()), "generated-source attestation differs")
    need([entry["module"] for entry in report["generated_sources"]] == GENERATED,
         "generated-source theorem inventory differs")
    need(report["dimensions"] == {
        "row": 764, "position": 440, "base": 14653, "exponent": 53, "mode": "ordinary",
        "instructions": 1119, "segment_fuel": 32, "segments": SEGMENTS, "cursors": SEGMENTS + 1,
        "generated_modules": SEGMENTS + 2, "staged_lean_files": SEGMENTS + 7, "final_cursor": [[], 0],
        "generated_placeholder_tokens": 0}, "generation dimensions differ")
    return {"commands": 6, "cursors": SEGMENTS + 1, "instructions": 1119,
            "pending_counts": emitted["pending_counts"],
            "canonical_proof_acceptance": False}


def canonical_gate(packet, args, result, manifest, job_lines, runtime_count, runtime_bytes):
    full = result["status"] == "passed"
    need(result["status"] in ("passed", "failed") and result["schema_version"] == 1 and
         result["session_id"] == SESSION and result["claim_commit"] == CLAIM and
         result["source_commit"] == args.source_commit and result["scope"] == manifest["scope"] and
         result["stock_checker_verdict"] is None and result["upstream_publication"] is None and
         result["runner_sha256"] == VERIFY and result["runtime_manifest_sha256"] == RUNTIME and
         result["memory_mib"] == 3500 and result["compile_seconds"] == 300 and
         result["kernel_seconds"] == 300, "canonical gate identity/limits differ")
    need(result["kernel_replay_semantics"] ==
         "A separate leanchecker --verbose process checks each newly built module; this is not --fresh transitive replay.",
         "kernel replay scope differs")
    runtime_check(result["runtime_before"], runtime_count, runtime_bytes)
    if full:
        runtime_check(result["runtime_after"], runtime_count, runtime_bytes)
        need("failure" not in result, "passing receipt also records failure")
    else:
        need(type(result.get("failure")) is dict and result["failure"].get("message"),
             "failed canonical receipt lacks its cause")
    need(digest(packet.get("evidence/verify.py")) == VERIFY, "canonical verifier source differs")
    source_root, runtime = result["source_root"], result["toolchain_root"]
    need(source_root.endswith("/e1052-row764-work/source") and
         runtime.endswith("/e1052-row764-runtime/runtime") and
         PurePosixPath(source_root).is_absolute() and PurePosixPath(runtime).is_absolute() and
         ".." not in PurePosixPath(source_root).parts and ".." not in PurePosixPath(runtime).parts,
         "unexpected actual hosted working directories")
    root = source_root[:-len("/source")]
    project, output = root + "/evidence/project", root + "/evidence"
    environment = {"PATH": runtime + "/bin:/usr/bin:/bin", "LEAN_PATH": project,
                   "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": output + "/tmp"}
    lean, checker = runtime + "/bin/lean", runtime + "/bin/leanchecker"
    strict = [lean, "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
    expected = [("compiler-version", [lean, "--version"], project, 30)]
    for module in MODULES:
        path = module.replace(".", "/") + ".lean"
        expected.append(("compile-" + module, strict + ["-o", path[:-5] + ".olean", path], project, 300))
        expected.append(("kernel-" + module, [checker, "--verbose", module], project, 300))
    expected.append(("compile-axiom-audit", strict + ["-o", "VerificationAxiomAudit.olean",
                                                     "VerificationAxiomAudit.lean"], project, 300))
    expected.append(("kernel-axiom-audit", [checker, "--verbose", "VerificationAxiomAudit"], project, 300))
    need(len(expected) == 2 * SEGMENTS + 15, "independent native plan count differs")
    commands = packet.json("evidence/commands.json")
    receipts = command_receipts(packet, "evidence", commands, expected, environment, job_lines, full)
    need(result["commands_total"] == len(commands) and
         result["commands_passed"] == sum(row["status"] == "passed" for row in commands),
         "native command summary differs")
    compiled, replayed = set(), set()
    for index, row in enumerate(receipts):
        if row["status"] != "passed":
            continue
        label, stdout = row["label"], row["stdout"]
        if label == "compiler-version":
            need(stdout.strip() == result.get("compiler_version") and
                 stdout.count("\n") == 1 and stdout.startswith("Lean (version 4.33.1,") and
                 "commit " + COMPILER in stdout, "actual compiler version differs")
        elif label == "compile-axiom-audit":
            compiled.add("VerificationAxiomAudit")
        elif label.startswith("compile-"):
            need(stdout == "", "strict source compilation produced diagnostics")
            compiled.add(label[len("compile-"):])
        elif label.startswith("kernel-"):
            module = "VerificationAxiomAudit" if label == "kernel-axiom-audit" else label[len("kernel-"):]
            need(stdout.splitlines().count("replaying " + module) == 1,
                 "kernel log lacks exact module replay marker: " + module)
            replayed.add(module)
    expected_objects = {module.replace(".", "/") + ".olean" for module in MODULES + ["VerificationAxiomAudit"]}
    actual_objects = {name[len("evidence/project/"):]: raw for name, raw in packet.files.items()
                      if name.startswith("evidence/project/") and
                      name.endswith((".olean", ".olean.private", ".olean.server", ".ilean", ".ir"))}
    need(set(actual_objects).issubset(expected_objects), "unexpected compiled native object")
    need(not full or set(actual_objects) == expected_objects, "complete native object inventory differs")
    declared = result["objects"]
    need([entry["path"] for entry in declared] == sorted(actual_objects), "native-object receipt inventory differs")
    headers = []
    for entry in declared:
        raw = actual_objects[entry["path"]]
        need(entry["bytes"] == len(raw) and entry["sha256"] == digest(raw), "native payload digest differs")
        module = entry["path"][:-len(".olean")].replace("/", ".")
        if module in compiled:
            headers.append({"module": module, **native_header(raw)})
    need(all(module.replace(".", "/") + ".olean" in actual_objects for module in compiled),
         "a successful compilation has no preserved native object")
    reports = []
    if "VerificationAxiomAudit" in compiled:
        audit = "".join("import " + module + "\n" for module in MODULES)
        audit += "\n" + "".join("#print axioms " + name + "\n" for name in TARGETS)
        audit_raw = packet.get("evidence/project/VerificationAxiomAudit.lean")
        need(audit_raw == audit.encode() and result["axiom_audit_source"] ==
             {"path": "VerificationAxiomAudit.lean", **binding(audit_raw)}, "named axiom audit differs")
        text = receipts[1 + 2 * len(MODULES)]["stdout"]
        pattern = re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms",
                             re.MULTILINE)
        seen = set()
        for match in pattern.finditer(text):
            name = match[1] or match[3]
            axioms = [name.strip() for name in (match[2] or "").split(",") if name.strip()]
            need(name not in seen and set(axioms).issubset(ALLOWED_AXIOMS) and
                 len(axioms) == len(set(axioms)), "duplicate/unapproved axiom report")
            seen.add(name)
            reports.append({"declaration": name, "axioms": axioms})
        need([row["declaration"] for row in reports] == TARGETS and
             pattern.sub("", text).strip() == "" and "sorryAx" not in text and
             result.get("axiom_reports") == reports, "literal named axiom report set differs")
    if full:
        need(len(commands) == 2 * SEGMENTS + 15 and len(headers) == SEGMENTS + 7 and len(reports) == SEGMENTS + 23 and
             compiled == replayed == set(MODULES + ["VerificationAxiomAudit"]),
             "complete native gate dimensions differ")
    return {"native_pass": full, "commands": len(commands), "passed_commands": result["commands_passed"],
            "named_axiom_reports": len(reports), "native_objects": len(actual_objects),
            "headers_checked": len(headers), "replayed_modules": len(replayed),
            "max_peak_rss_bytes": max((row["peak_rss_bytes"] for row in receipts), default=0),
            "slowest_command": max(({"label": row["label"], "elapsed_seconds": row["elapsed_seconds"]}
                                    for row in receipts), key=lambda row: row["elapsed_seconds"], default=None),
            "failure": result.get("failure"), "headers": headers}


def hosted_identity(args):
    run = unique_json(args.run_json.read_bytes())
    jobs = unique_json(args.jobs_json.read_bytes())
    need(run["id"] == args.run_id and run["run_attempt"] == args.attempt and
         run["head_sha"] == args.workflow_commit and run["status"] == "completed" and
         run["repository"]["full_name"] == "tharunekam/math-work" and
         run["path"] == ".github/workflows/e1052-row764-026b.yml", "actual GitHub run identity differs")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "missing or unexpected hosted jobs")
    job = jobs["jobs"][0]
    need(job["id"] == args.job_id and job["run_id"] == args.run_id and
         job["head_sha"] == args.workflow_commit and job["status"] == "completed" and
         job["name"] == "row764", "actual GitHub job identity differs")
    need(stamp(job["started_at"]) <= stamp(job["completed_at"]), "invalid hosted job time interval")
    raw = args.job_log.read_bytes()
    text = raw.decode("utf-8")
    need(text.strip(), "empty actual hosted job log")
    lines = text.splitlines()
    return run, job, lines, {"run": binding(args.run_json.read_bytes()),
                           "jobs": binding(args.jobs_json.read_bytes()), "job_log": binding(raw)}


def publication(packet, args, job_lines):
    run_path = PACKET + "/runs/%d-%d" % (args.run_id, args.attempt)
    raw = git(args.repository, "show", args.evidence_commit + ":" + run_path + "/publication-binding.json")
    record = unique_json(raw)
    need(record["session_id"] == SESSION and record["claim_commit"] == CLAIM and
         record["run_id"] == args.run_id and record["attempt"] == args.attempt and
         record["workflow_source_commit"] == args.workflow_commit and
         record["status"] == "NATIVE_EVIDENCE_PENDING_INDEPENDENT_REVIEW" and
         record["root_proved"] is False and record["archive"] == {
             "path": "row764-complete.tar.gz", "bytes": len(packet.raw), "sha256": args.archive_sha256},
         "Git evidence publication binding differs")
    blob = git(args.repository, "rev-parse", args.evidence_commit + ":" + run_path +
               "/row764-complete.tar.gz").decode().strip()
    need(blob == binding(packet.raw)["git_blob"], "archive bytes differ from actual pushed evidence Git blob")
    observations = []
    for line in job_lines:
        marker = "ROW764_PUBLICATION "
        if marker in line:
            try:
                observations.append(unique_json(line.split(marker, 1)[1]))
            except (ValueError, RuntimeError):
                pass
    matching = [row for row in observations if row.get("mode") == "evidence"]
    need(len(matching) == 1 and matching[0]["commit"] == args.evidence_commit and
         matching[0]["record"] == record, "actual hosted evidence-publication output differs")
    candidate = record["candidate"]
    if candidate is not None:
        need(args.source_commit is not None and candidate["source_commit"] == args.source_commit and
             candidate["session_id"] == SESSION and candidate["claim_commit"] == CLAIM and
             candidate["workflow_source_commit"] == args.workflow_commit and
             candidate["run_id"] == args.run_id and candidate["attempt"] == args.attempt and
             candidate["status"] == "CANDIDATE_NATIVE_GATE_PENDING" and
             packet.json("candidate-publication.json") == candidate, "candidate publication identity differs")
        matching = [row for row in observations if row.get("mode") == "candidate"]
        need(len(matching) == 1 and matching[0]["commit"] == args.source_commit and
             matching[0]["record"] == candidate, "actual candidate-publication job output differs")
        paths = [module.replace(".", "/") + ".lean" for module in GENERATED] + [
            PACKET + "/generation/row764-cursors.json",
            PACKET + "/generation/row764-generated-manifest.json"]
        need([row["path"] for row in candidate["files"]] == paths, "published candidate inventory differs")
        for row in candidate["files"]:
            path = row["path"]
            archived = "source/" + path if path.startswith(PROOF) else path[len(PACKET)+1:]
            data = packet.get(archived)
            need(row["bytes"] == len(data) and row["sha256"] == digest(data) and
                 git(args.repository, "show", args.source_commit + ":" + path) == data,
                 "candidate publication source bytes differ")
    return record


def generation_failure_prefix(packet, args, job_lines):
    report = packet.json("generation-evidence/generation-result.json")
    need(report["row"] == 764, "generation receipt identifies a different original row")
    need(report["status"] == "FAILED_GENERATION" and report["proof_accepted"] is False and
         report["root_proved"] is False and report["stock_checker_verdict"] is None and
         report["session_id"] == SESSION and report["claim_commit"] == CLAIM and
         report["source_commit"] == args.workflow_commit and report["failure"].get("message"),
         "incomplete packet is not an explicit failed generation receipt")
    runtime_raw = packet.get("generation-evidence/runtime-manifest.json")
    legacy = "5910e1969f7c8ee8b3755437d6d9f015ed9461c06b76ee95cb8477b6f35f62f0"
    runtime_sha = digest(runtime_raw)
    need(runtime_sha in (RUNTIME, legacy) and report["runtime_manifest_sha256"] == runtime_sha,
         "generation-prefix runtime is not one of the documented exact manifests")
    need(digest(packet.get("generation-evidence/verify.py")) == VERIFY, "prefix helper differs")
    for entry in report["inputs"]:
        data = packet.get(entry["work_path"])
        need(binding(data) == {key: entry[key] for key in ("bytes", "sha256", "git_blob")} and
             git(args.repository, "show", args.workflow_commit + ":" + PACKET + "/" + entry["packet_path"]) == data,
             "failed generation source differs from actual workflow commit")
        if entry["work_path"].startswith("source/"):
            path = entry["work_path"][len("source/"):]
            need(path in FIXED and binding(data) == FIXED[path], "prefix immutable source differs")
    commands = packet.json("generation-evidence/commands.json")
    need(commands and len(commands) <= 6 and report["commands_total"] == len(commands) and
         report["commands_passed"] == sum(row["status"] == "passed" for row in commands),
         "failed generation command count differs")
    stage = commands[0]["cwd"]
    need(stage.endswith("/e1052-row764-work/source"), "unexpected prefix source stage")
    root = stage[:-len("/source")]
    environment = commands[0]["environment"]
    runtime = environment["PATH"].split(":/usr/bin:/bin")[0][:-len("/bin")]
    need(runtime.endswith("/e1052-row764-runtime/runtime") and environment ==
         {"PATH": runtime + "/bin:/usr/bin:/bin", "LEAN_PATH": stage, "LANG": "C.UTF-8",
          "LC_ALL": "C.UTF-8", "TMPDIR": root + "/generation-evidence/tmp"},
         "failed generation environment differs")
    first = commands[0]["argv"]
    need(len(first) == 5 and first[:2] == ["git", "-C"] and
         first[2].endswith("/packet/" + PACKET) and first[3:] == ["rev-parse", "HEAD"],
         "prefix checkout command differs")
    strict = [runtime + "/bin/lean", "--trust=0", "-j1", "-DElab.async=false",
              "-DwarningAsError=true", "-M3500"]
    expected = [("input-checkout", first, stage, None)]
    for module in MODULES[:3]:
        path = module.replace(".", "/") + ".lean"
        expected.append(("prepare-" + module, strict + ["-o", path[:-5] + ".olean", path], stage, None))
    expected.append(("generate-untrusted-cursors", strict + ["--run", "GenerateRow764.lean"],
                     root + "/generation", None))
    python = commands[5]["argv"][0] if len(commands) > 5 else "/usr/bin/python3"
    expected.append(("emit-candidate-sources", [python, "-I", "generate_modules.py"],
                     root + "/generation", None))
    receipts = command_receipts(packet, "generation-evidence", commands, expected, environment, job_lines, False)
    need(receipts[0]["stdout"].strip() == args.workflow_commit, "prefix actual checkout differs")
    return {"status": "AUTHENTICATED_GENERATION_FAILURE", "native_pass": False,
            "canonical_commands": 0, "generation_commands": len(commands),
            "runtime_manifest_sha256": runtime_sha,
            "complete_current_runtime": runtime_sha == RUNTIME,
            "failure": report["failure"],
            "failed_command": next(({"label": row["label"], "stderr": row["stderr"]}
                                    for row in reversed(receipts) if row["status"] == "failed"), None)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--source-commit")
    parser.add_argument("--workflow-commit", required=True)
    parser.add_argument("--evidence-commit", required=True)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--attempt", type=int, required=True)
    parser.add_argument("--job-id", type=int, required=True)
    parser.add_argument("--run-json", type=Path, required=True)
    parser.add_argument("--jobs-json", type=Path, required=True)
    parser.add_argument("--job-log", type=Path, required=True)
    parser.add_argument("--serializer-source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--require-pass", action="store_true")
    args = parser.parse_args()
    need(not args.output.exists(), "refusing to overwrite an authentication receipt")
    report = {"schema_version": 1, "session_id": SESSION, "status": "REJECTED_PACKET",
              "native_pass": False, "root_proved": False, "stock_checker_verdict": None,
              "scope": "Original row764 only; authenticate the exact hosted transcript and payloads.",
              "trust_scope": "No archived program or Lean is executed. Runtime binaries are pinned recorded attestations, not included payloads. Kernel acceptance is the source-bound hosted leanchecker transcript, not a fresh local replay.",
              "run_id": args.run_id, "attempt": args.attempt, "job_id": args.job_id,
              "workflow_commit": args.workflow_commit, "source_commit": args.source_commit,
              "evidence_commit": args.evidence_commit,
              "authenticator": binding(Path(__file__).read_bytes())}
    try:
        for commit in (args.workflow_commit, args.evidence_commit):
            need(re.fullmatch(r"[0-9a-f]{40}", commit), "full immutable Git commits required")
        need(args.source_commit is None or re.fullmatch(r"[0-9a-f]{40}", args.source_commit),
             "invalid candidate source commit")
        need(re.fullmatch(r"[0-9a-f]{64}", args.archive_sha256), "explicit archive SHA256 required")
        need(args.run_id > 0 and args.attempt > 0 and args.job_id > 0, "invalid hosted identity")
        args.repository = args.repository.resolve(strict=True)
        for commit in {args.workflow_commit, args.evidence_commit, CLAIM} | (
                {args.source_commit} if args.source_commit else set()):
            need(git(args.repository, "rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
                 "required immutable commit is missing")
        git(args.repository, "merge-base", "--is-ancestor", CLAIM, args.workflow_commit)
        git(args.repository, "merge-base", "--is-ancestor", args.workflow_commit, args.evidence_commit)
        if args.source_commit:
            git(args.repository, "merge-base", "--is-ancestor", args.workflow_commit, args.source_commit)
            git(args.repository, "merge-base", "--is-ancestor", args.source_commit, args.evidence_commit)
        raw = args.archive.read_bytes()
        need(len(raw) < 50 * 1024 * 1024 and digest(raw) == args.archive_sha256, "archive pin differs")
        packet = Packet(raw)
        report["archive"] = {**binding(raw), "members": packet.member_count,
                             "regular_files": len(packet.files), "uncompressed_bytes": packet.uncompressed_bytes,
                             "gzip_crc_checked": True, "links_or_devices": 0}
        serializer = args.serializer_source.read_bytes()
        need(binding(serializer)["git_blob"] == SERIALIZER_BLOB and
             digest(serializer) == SERIALIZER_SHA256, "official serializer source pin differs")
        report["serializer_source"] = {**binding(serializer),
            "url": "https://github.com/leanprover/lean4/blob/" + COMPILER + "/src/library/module.cpp"}
        run, job, lines, report["hosted_metadata"] = hosted_identity(args)
        if args.source_commit is not None:
            report["observed_native_plan"] = bind_observed_plan(packet, args)
        published = publication(packet, args, lines)
        report["workflow_conclusion"] = run["conclusion"]
        report["job_conclusion"] = job["conclusion"]
        report["generation_index_files"] = packet.index("generation-evidence")
        if "evidence/result.json" not in packet.files:
            need(published["native_status"] == "NOT_REACHED" and published["candidate"] is None,
                 "missing canonical packet has a native/candidate success claim")
            report.update(generation_failure_prefix(packet, args, lines))
        else:
            need(args.source_commit is not None, "actual candidate source commit is required")
            report["canonical_index_files"] = packet.index("evidence")
            result = packet.json("evidence/result.json")
            need(published["native_status"] == result["status"], "published/native verdict differs")
            workflow = git(args.repository, "show", args.workflow_commit + ":.github/workflows/e1052-row764-026b.yml")
            need(digest(workflow) == WORKFLOW, "actual native workflow invocation differs from reviewed bytes")
            report["workflow_source"] = binding(workflow)
            for name, expected in (("verify.py", VERIFY), ("generate.py", ORCHESTRATOR),
                                   ("build_manifest.py", BUILDER), ("setup_runtime.py", SETUP),
                                   ("publish_owned.py", PUBLISHER)):
                data = git(args.repository, "show", args.workflow_commit + ":" + PACKET + "/harness/" + name)
                need(digest(data) == expected, "actual hosted proof harness differs: " + name)
            count, total = runtime_manifest(packet)
            report["runtime"] = {"manifest_sha256": RUNTIME, "files_and_symlinks": count,
                                 "regular_file_bytes": total, "executable_sha256": BINARY,
                                 "archive_sha256": RELEASE, "runtime_binary_payloads_included": False}
            manifest, checked = authenticate_sources(packet, args, result)
            report["source_manifest"] = binding(packet.get("evidence/source-manifest.json"))
            report["literal_sources"] = len(checked)
            report["literal_contracts"] = 3
            report["generation"] = generation(packet, args, result, count, total, lines)
            report["canonical"] = canonical_gate(packet, args, result, manifest, lines, count, total)
            status_lines = []
            expected_receipt = result["source_root"][:-len("/source")] + "/evidence/result.json"
            for line in lines:
                start = line.find("{")
                if start >= 0:
                    try:
                        value = unique_json(line[start:])
                    except (ValueError, RuntimeError):
                        continue
                    if type(value) is dict and value.get("receipt") == expected_receipt:
                        status_lines.append(value)
            need(len(status_lines) == 1 and status_lines[0] == {
                "status": result["status"], "receipt": expected_receipt, "failure": result.get("failure")},
                "actual hosted canonical final receipt differs")
            report["native_pass"] = report["canonical"]["native_pass"]
            if report["native_pass"]:
                need(run["conclusion"] == job["conclusion"] == "success", "native pass has unresolved hosted failure")
                report["status"] = "AUTHENTICATED_NATIVE_PASS"
            else:
                report["status"] = "AUTHENTICATED_FAILED_NATIVE_PREFIX"
        report["packet_inventory"] = [
            {"path": name, "bytes": len(data), "sha256": digest(data)}
            for name, data in sorted(packet.files.items())]
        report["archive_unchanged"] = digest(args.archive.read_bytes()) == args.archive_sha256
        need(report["archive_unchanged"], "archive changed during authentication")
    except Exception as error:
        report["status"] = "REJECTED_PACKET"
        report["native_pass"] = False
        report["failure"] = {"type": type(error).__name__, "message": str(error)}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as out:
        out.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report.get(key) for key in
                      ("status", "native_pass", "run_id", "source_commit", "failure")}, sort_keys=True))
    return 0 if report["status"].startswith("AUTHENTICATED_") and (
        report["native_pass"] or not args.require_pass) else 1


if __name__ == "__main__":
    sys.exit(main())
