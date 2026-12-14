"""Validate the exact recorded GPath custom-module gate; never execute archive contents.

This is artifact/receipt validation, not another Lean or kernel run. The recorded
gate covers the original donor and fourteen-container adapter, not Erdős 128 root.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import stat
import zipfile

REPOSITORY = "tharunekam/math-work"
REPOSITORY_ID = 1481102258
SESSION = "sess-20261214-0559-941d"
BRANCH = "swarm/problem-Erdos128.erdos_128"
RUN_ID = 49229106807
ATTEMPT = 1
EVENT_SHA = "9716b1e984ea69e45609a6af0696880125b257f9"
CONTROL_SHA = "0b263a98cb5946a238f98ed5d62504503c59d308"
SOURCE_SHA = "ffb06b9def8dfcff70f44932e993b714bc80d278"
REPAIR_RUN = 49230482363
REPAIR_SHA = "d17a8170af87ca59e3f2770fc0520016f830543c"
OLD_RUN = "47996453890"
OLD_EVENT = "f3cf526450479c738223ebe74b4e9262641d5741"
PLAN_SHA = "bee1b4bfe3f53a1c6efe602e999adccbc6034e01791b0fa15a16a019d4efe10a"
VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
SCOPE = "Original real GPath donor and fourteen-container adapter only; not registered Erdős 128 closure"
TRUST = "ordinary pinned imported environment; not --fresh"
SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ir")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\Z")
SAFE_PATH = re.compile(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*\Z")
HERE = Path(__file__).resolve().parent
PIN_BINDING = {"bytes": 1436, "git_blob": "3afd31ad88ed459f25f8f8ed8622927dba7ccb4f",
               "sha256": "a70d9235cab993c831ba217d4bb70f63cd753d75aededa71a02fc3399034120b"}
REQUEST_BINDING = {"bytes": 5670, "git_blob": "f1e1cddcd34f7f838572bb41e10057e15a9f259a",
                   "sha256": "ca539c0816d0ef3d1efb8060af468856c907d83fe4ff7ba1be93621e90b215ae"}
ARTIFACTS = json.loads(r'''[
  {
    "id": 16725865394,
    "name": "gpath941d-kernel-0-49229106807-1",
    "size": 786778,
    "sha256": "2da07b3cd4093cef033ea76097fc45c7dc5ccf99d695c2796917b6be81e03f2e",
    "index": 0,
    "mode": "shard",
    "job_id": 151448566562
  },
  {
    "id": 16724293376,
    "name": "gpath941d-kernel-1-49229106807-1",
    "size": 787612,
    "sha256": "f49ddc1ddb009fb61c94caee60fbdda01fefa39d8458c4d0bf5acd3d01de7548",
    "index": 1,
    "mode": "shard",
    "job_id": 151448566738
  },
  {
    "id": 16723999303,
    "name": "gpath941d-kernel-2-49229106807-1",
    "size": 780747,
    "sha256": "1980ff2f1a2c04723960aadcf5ab932592f6aeb45412d84b4092903e4af31187",
    "index": 2,
    "mode": "shard",
    "job_id": 151448566541
  },
  {
    "id": 16725261398,
    "name": "gpath941d-kernel-3-49229106807-1",
    "size": 783177,
    "sha256": "c186d4d7ab7190d2cdb3ca14a794cdbdfc056162d8a444fe529e45adb0b10869",
    "index": 3,
    "mode": "shard",
    "job_id": 151448566611
  },
  {
    "id": 16724644992,
    "name": "gpath941d-kernel-4-49229106807-1",
    "size": 784503,
    "sha256": "dba349b00359b42a3a54f289379fa05db7b6a3b17aa1740ad6febaa0f06b4eb6",
    "index": 4,
    "mode": "shard",
    "job_id": 151448566489
  },
  {
    "id": 16725860188,
    "name": "gpath941d-kernel-5-49229106807-1",
    "size": 778679,
    "sha256": "f4e2e96627ba08b697bee6824bae51803f6979f4154cb8960b3ce573ce071e76",
    "index": 5,
    "mode": "shard",
    "job_id": 151448566623
  },
  {
    "id": 16725518055,
    "name": "gpath941d-kernel-6-49229106807-1",
    "size": 785166,
    "sha256": "d311e707405d437e72f3988a1bedae9a808a619453b09ea00014124acb4cc1f3",
    "index": 6,
    "mode": "shard",
    "job_id": 151448566521
  },
  {
    "id": 16724946513,
    "name": "gpath941d-kernel-7-49229106807-1",
    "size": 779596,
    "sha256": "ff7cbeaefe1a0b9a912e0cae41c49d3b5a364502873455dccf5a868be8d14222",
    "index": 7,
    "mode": "shard",
    "job_id": 151448566634
  },
  {
    "id": 16725012106,
    "name": "gpath941d-kernel-8-49229106807-1",
    "size": 781937,
    "sha256": "e080dc655b1225c7e0b0bc37ef98ab55d60ddbab46bf85001fcc1e43bd665a96",
    "index": 8,
    "mode": "shard",
    "job_id": 151448566678
  },
  {
    "id": 16725093267,
    "name": "gpath941d-kernel-9-49229106807-1",
    "size": 783271,
    "sha256": "bcd07ef34574b4ad4717070a5ec9c6fd916da58dadded9c6020f8ca782cb1561",
    "index": 9,
    "mode": "shard",
    "job_id": 151448566621
  },
  {
    "id": 16724613104,
    "name": "gpath941d-kernel-10-49229106807-1",
    "size": 788208,
    "sha256": "f3ee2074bde6e3fd389418068bdb1c209af8ddd9792432f152c66689e0f3e872",
    "index": 10,
    "mode": "shard",
    "job_id": 151448566868
  },
  {
    "id": 16724603183,
    "name": "gpath941d-kernel-11-49229106807-1",
    "size": 785706,
    "sha256": "4682b2ac03511902ae90e27ebc684101f7d22dbd94f4a71c486e6421ab4349ec",
    "index": 11,
    "mode": "shard",
    "job_id": 151448566720
  },
  {
    "id": 16726309723,
    "name": "gpath941d-final-49229106807-1",
    "size": 1474213,
    "sha256": "b997b3983a33212e519ca8937f22a8379b867f1545c56c8db5ee392cafde5cef",
    "index": null,
    "mode": "final",
    "job_id": 151459358929
  }
]''')
EXPECTED_BINARIES = {
    "lake": {"bytes": 13840, "git_blob": "22c43a019d98fa50159dd8365e9afc870305a561",
             "sha256": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3"},
    "lean": {"bytes": 9024, "git_blob": "d37637007c37f3172d7f7f1f922c990540cbe8a4",
             "sha256": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"},
    "leanchecker": {"bytes": 50896, "git_blob": "2d3d566ed87c2c13e0f09be04080f5f78cef5988",
                    "sha256": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"},
}
MATHLIB_BINDING = {"bytes": 768392, "git_blob": "06fa788de6915b4c40402c319429219de0c816e1",
                   "sha256": "35ab1ec9b0fad25ed6f1f267d045812c90505d81472bcaafb6b93d0e05938ff7"}


class GateError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise GateError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def binding(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def json_read(raw):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                          parse_constant=lambda x: (_ for _ in ()).throw(GateError("non-finite JSON")))
    except (UnicodeError, ValueError):
        raise GateError("invalid UTF-8 JSON") from None


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def digest(value):
    return isinstance(value, str) and HEX64.fullmatch(value) is not None


def valid_binding(value, positive=False):
    return (isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and value["bytes"] >= (1 if positive else 0)
            and digest(value["sha256"]) and isinstance(value["git_blob"], str)
            and HEX40.fullmatch(value["git_blob"]) is not None)


def canonical(value):
    require(isinstance(value, str) and SAFE_PATH.fullmatch(value)
            and str(PurePosixPath(value)) == value
            and not PurePosixPath(value).is_absolute()
            and all(p not in (".", "..") for p in PurePosixPath(value).parts),
            "unsafe archive/member path")
    return value


def module_relative(name):
    require(isinstance(name, str) and MODULE.fullmatch(name), "invalid module name")
    return name.replace(".", "/")


def control_inputs():
    raw_pins = (HERE / "pins.json").read_bytes()
    raw_request = (HERE / "request.json").read_bytes()
    require(binding(raw_pins) == PIN_BINDING and binding(raw_request) == REQUEST_BINDING,
            "immutable control input binding changed")
    pins, request = json_read(raw_pins), json_read(raw_request)
    require(request["source_commit"] == SOURCE_SHA and request["session_id"] == SESSION,
            "wrong exact proof source")
    return pins, request


class Bundle:
    def __init__(self, spec, raw):
        require(len(raw) == spec["size"] and sha(raw) == spec["sha256"],
                "proof artifact ZIP size/SHA256 mismatch")
        self.spec = spec
        self.files = {}
        self.allowed = set()
        self.members = {}
        total = 0
        try:
            with zipfile.ZipFile(io.BytesIO(raw)) as archive:
                infos = archive.infolist()
                require(1 <= len(infos) <= 2000, "unexpected ZIP member count")
                seen = set()
                for info in infos:
                    name = canonical(info.filename.rstrip("/") if info.is_dir() else info.filename)
                    require(name not in seen, "duplicate ZIP member")
                    seen.add(name)
                    require(name.split("/")[0] in ("gpath-environment", "gpath-evidence"),
                            "unexpected artifact root")
                    mode = info.external_attr >> 16
                    require(not (info.flag_bits & 1), "encrypted ZIP member")
                    if info.is_dir():
                        require(stat.S_IFMT(mode) in (0, stat.S_IFDIR) and info.file_size == 0,
                                "invalid directory entry")
                        self.members[info.filename] = {"bytes": 0, "sha256": sha(b""), "kind": "directory"}
                        continue
                    require(stat.S_IFMT(mode) in (0, stat.S_IFREG), "non-regular ZIP member")
                    require(0 <= info.file_size <= 64 * 1024 ** 2, "oversized ZIP member")
                    total += info.file_size
                    require(total <= 256 * 1024 ** 2, "expanded ZIP exceeds bound")
                    data = archive.read(info)
                    require(len(data) == info.file_size, "ZIP member length mismatch")
                    self.files[name] = data
                    self.members[name] = {"bytes": len(data), "sha256": sha(data), "kind": "file"}
        except (zipfile.BadZipFile, EOFError, OSError):
            raise GateError("invalid ZIP stream") from None

    def get(self, name):
        canonical(name)
        require(name in self.files, "missing artifact member: " + name)
        self.allowed.add(name)
        return self.files[name]

    def obj(self, name):
        return json_read(self.get(name))

    def indexes(self):
        for root in ("gpath-environment", "gpath-evidence"):
            entries = {}
            for line in self.get(root + "/SHA256SUMS").decode("utf-8").splitlines():
                match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
                require(match is not None, "malformed SHA256SUMS")
                name = canonical(match[2])
                require(name not in entries, "duplicate SHA256SUMS entry")
                entries[name] = match[1]
            actual = {p[len(root) + 1:]: sha(data) for p, data in self.files.items()
                      if p.startswith(root + "/") and p != root + "/SHA256SUMS"}
            require(entries == actual, "SHA256SUMS does not bind every member")

    def finish(self):
        require(set(self.files) == self.allowed,
                "unexpected artifact files: " + ", ".join(sorted(set(self.files) - self.allowed)[:5]))
        file_parents = {"/".join(p.split("/")[:n]) for p in self.files
                        for n in range(1, len(p.split("/")))}
        require(all(not name.endswith("/") or name.rstrip("/") in file_parents
                    for name in self.members), "unexpected ZIP directory")


def time_fields(record):
    for key in ("started_at_utc", "ended_at_utc"):
        require(isinstance(record.get(key), str), "missing timestamp")
    try:
        start = dt.datetime.fromisoformat(record["started_at_utc"])
        end = dt.datetime.fromisoformat(record["ended_at_utc"])
    except ValueError:
        raise GateError("invalid timestamp") from None
    require(start.utcoffset() == dt.timedelta(0) and end.utcoffset() == dt.timedelta(0)
            and start <= end, "invalid UTC command interval")


def commands(bundle, root):
    records = bundle.obj(root + "/commands.json")
    require(isinstance(records, list) and records, "missing command records")
    result = []
    keys = {"label", "command", "cwd", "started_at_utc", "ended_at_utc",
            "seconds", "exit_code", "stdout", "stderr", "timeout_seconds"}
    for index, rec in enumerate(records):
        require(isinstance(rec, dict) and set(rec) == keys, "unexpected command record fields")
        require(type(rec["exit_code"]) is int and rec["exit_code"] == 0,
                "recorded command did not exit zero")
        require(isinstance(rec["label"], str)
                and re.fullmatch(r"[A-Za-z0-9_.-]+", rec["label"]), "invalid command label")
        require(isinstance(rec["command"], list) and rec["command"]
                and all(isinstance(x, str) for x in rec["command"]), "invalid argv")
        require(type(rec["timeout_seconds"]) is int and 1 <= rec["timeout_seconds"] <= 7200
                and type(rec["seconds"]) in (int, float) and rec["seconds"] >= 0,
                "invalid command timing bound")
        time_fields(rec)
        streams = {}
        for stream in ("stdout", "stderr"):
            expected_path = f"{index:04d}-{rec['label']}.{stream}"
            entry = rec[stream]
            require(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256", "git_blob"}
                    and entry["path"] == expected_path, "raw stream path mismatch")
            data = bundle.get(root + "/" + expected_path)
            require({k: entry[k] for k in ("bytes", "sha256", "git_blob")} == binding(data),
                    "raw command stream binding mismatch")
            streams[stream] = data
        result.append((rec, streams["stdout"], streams["stderr"]))
    return result


def command_matches(row, label, argv, cwd, timeout):
    rec, out, err = row
    require(rec["label"] == label and rec["command"] == [str(x) for x in argv]
            and rec["cwd"] == cwd and rec["timeout_seconds"] == timeout,
            "exact command/flags/cwd mismatch: " + label)
    return out, err


def environment(bundle, pins):
    root = "gpath-environment"
    runtime_raw = bundle.get(root + "/runtime.json")
    runtime = json_read(runtime_raw)
    outcome = bundle.obj(root + "/result.json")
    lake_raw = bundle.get(root + "/lake-manifest.json")
    lake_manifest = json_read(lake_raw)
    recs = commands(bundle, root)
    require(outcome["status"] == "prepared" and outcome["scope"] == "Pinned environment only"
            and outcome["pins"] == PIN_BINDING and outcome["runtime"] == "runtime.json"
            and outcome["formal_manifest"] == binding(lake_raw),
            "environment result did not authenticate preparation")
    time_fields(outcome)
    require(outcome["lean_release_archive"] == {
        "bytes": 570405234, "sha256": pins["lean_release_sha256"]},
        "Lean release archive binding mismatch")
    require(runtime["schema_version"] == 1 and runtime["status"] == "prepared"
            and runtime["pins"] == PIN_BINDING and runtime["compiler_version"] == VERSION
            and runtime["package_revisions"] == pins["packages"]
            and runtime["binaries"] == EXPECTED_BINARIES
            and runtime["mathlib_root_object"] == MATHLIB_BINDING,
            "runtime differs from exact prepared environment")
    require({p["name"]: p["rev"] for p in lake_manifest["packages"]} == pins["packages"]
            and len(lake_manifest["packages"]) == len(pins["packages"]),
            "package manifest mismatch")
    formal = runtime["formal_directory"]
    require(isinstance(formal, str) and PurePosixPath(formal).is_absolute()
            and PurePosixPath(formal).name == "gpath-formal", "wrong formal directory")
    temp = str(PurePosixPath(formal).parent)
    toolchain = temp + "/gpath-toolchain"
    binaries = {"compiler": toolchain + "/bin/lean", "checker": toolchain + "/bin/leanchecker",
                "lake": toolchain + "/bin/lake"}
    require(all(runtime[k] == v for k, v in binaries.items()), "wrong runtime binary paths")
    compiler, lake = binaries["compiler"], binaries["lake"]
    archive = temp + "/e128-lean-4.33.1-linux.tar.zst"
    expected = [
        ("download-lean", ["curl", "--fail", "--location", "--retry", "3",
                          "--output", archive, pins["lean_release_url"]], temp, 1200),
        ("extract-lean", ["tar", "--zstd", "-xf", archive, "--strip-components=1",
                         "-C", toolchain], temp, 1200),
        ("formal-init", ["git", "init"], formal, 1800),
        ("formal-remote", ["git", "remote", "add", "origin", pins["formal_repository"]], formal, 1800),
        ("formal-fetch", ["git", "fetch", "--depth=1", "--no-tags", "origin",
                          pins["formal_commit"]], formal, 600),
        ("formal-checkout", ["git", "checkout", "--detach", pins["formal_commit"]], formal, 1800),
        ("compiler-version", [compiler, "--version"], formal, 1800),
        ("formal-commit", ["git", "rev-parse", "HEAD"], formal, 1800),
        ("mathlib-cache", [lake, "exe", "cache", "get"], formal, 1800),
    ]
    for package in lake_manifest["packages"]:
        name = package["name"]
        expected.append(("package-" + name, ["git", "rev-parse", "HEAD"],
                         formal + "/.lake/packages/" + name, 1800))
    expected.append(("lake-path", [lake, "env", "printenv", "LEAN_PATH"], formal, 1800))
    require(len(recs) == len(expected) == 19, "unexpected preparation command coverage")
    for row, (label, argv, cwd, timeout) in zip(recs, expected):
        out, err = command_matches(row, label, argv, cwd, timeout)
        if label == "compiler-version":
            require(out == (VERSION + "\n").encode() and not err, "compiler version output mismatch")
        if label == "formal-commit":
            require(out.decode().strip() == pins["formal_commit"] and not err, "formal commit mismatch")
        if label.startswith("package-"):
            require(out.decode().strip() == pins["packages"][label[8:]] and not err,
                    "package checkout mismatch")
    path_value = recs[-1][1].decode().strip()
    require(path_value and not recs[-1][2], "lake path command diagnostics")
    paths = [formal] + [posixpath.normpath(posixpath.join(formal, p))
                       for p in path_value.split(":") if p]
    require(runtime["vars"]["LEAN_PATH"] == ":".join(paths)
            and runtime["vars"]["PATH"].startswith(toolchain + "/bin:"),
            "runtime search path differs from captured lake environment")
    require(isinstance(runtime["unbuilt_optional_search_paths"], list)
            and set(runtime["unbuilt_optional_search_paths"]) <= set(paths),
            "invalid optional path report")
    return runtime, runtime_raw, {
        "result_binding": binding(bundle.get(root + "/result.json")),
        "runtime_binding": binding(runtime_raw), "commands": len(recs),
        "compiler_version": VERSION, "binaries": runtime["binaries"],
        "mathlib_root_object": runtime["mathlib_root_object"],
        "formal_commit": pins["formal_commit"], "package_revisions": pins["packages"],
    }


def validate_plan(raw):
    require(sha(raw) == PLAN_SHA, "original plan digest mismatch")
    plan = json_read(raw)
    require(isinstance(plan, dict) and set(plan) == {"shards", "final", "sources", "leaves"}
            and plan["leaves"] == 727 and isinstance(plan["sources"], dict)
            and len(plan["sources"]) == 2909, "original plan dimensions mismatch")
    require(all(isinstance(n, str) and digest(v) for n, v in plan["sources"].items()),
            "invalid plan source binding")
    nodes = {n[6:] for n in plan["sources"] if n.startswith("GPRealRoot")}
    require(len(nodes) == 1453 and all(re.fullmatch(r"Root[LR]*", n) for n in nodes),
            "invalid real tree")
    require(set(plan["sources"]) == {"GPReal" + n for n in nodes} | {"GPath" + n for n in nodes}
            | {"GPRealBase", "GPHeavyPath", "GPathKernel"}, "unexpected source modules")
    shards, final, visited = [[] for _ in range(12)], [], set()
    cursor = 0
    def visit(name):
        nonlocal cursor
        require(name in nodes and name not in visited, "malformed source tree")
        visited.add(name)
        children = (name + "L" in nodes, name + "R" in nodes)
        require(children[0] == children[1], "non-complementary split")
        if children[0]:
            left, right = visit(name + "L"), visit(name + "R")
            first, last = left[0], right[1]
        else:
            first = last = cursor * 12 // 727
            cursor += 1
        (shards[first] if first == last else final).append(name)
        return first, last
    visit("Root")
    require(cursor == 727 and visited == nodes and plan["shards"] == shards
            and plan["final"] == final and len(final) == 89, "source postorder mismatch")
    return plan


def short_member(entry, positive=False):
    return (isinstance(entry, dict) and set(entry) == {"bytes", "sha256"}
            and type(entry["bytes"]) is int and entry["bytes"] >= (1 if positive else 0)
            and digest(entry["sha256"]))


def artifact_record(record, pin, name, index):
    normalized = {k: pin[k] for k in ("repository", "id", "size_in_bytes", "sha256")}
    normalized.update(name=name, index=index)
    require(record["spec"] == normalized
            and record["zip"] == {"bytes": pin["size_in_bytes"], "sha256": pin["sha256"]}
            and type(record["verified_cached_zip"]) is bool
            and record["zip_cache_disposition"] == "deleted_after_evidence_write",
            "historical artifact/cache binding mismatch")
    meta = record["api_metadata"]
    require(meta["id"] == pin["id"] and meta["name"] == name
            and meta["size_in_bytes"] == pin["size_in_bytes"]
            and meta["digest"] == "sha256:" + pin["sha256"] and meta["expired"] is False,
            "historical API metadata mismatch")
    run = meta["workflow_run"]
    require(run["id"] == int(OLD_RUN) and run["head_sha"] == OLD_EVENT
            and run["repository_id"] == REPOSITORY_ID and run["head_repository_id"] == REPOSITORY_ID,
            "historical source/run binding mismatch")


def reuse_record(bundle, request, selected, plan):
    prefix = "gpath-evidence/reuse/"
    raw = bundle.get(prefix + "reuse-manifest.json")
    record = json_read(raw)
    progress = bundle.obj(prefix + "reuse-progress.json")
    require(record["schema"] == 1 and record["session"] == SESSION
            and record["status"] == "AUTHENTICATED_ARTIFACTS_NOT_A_NEW_LEAN_OR_KERNEL_VERDICT"
            and record["archive_cache_policy"] == "delete_after_authenticated_staging_and_evidence_write"
            and record["keep_archives"] is False and record["source_count"] == 2909
            and record["staged_shard_indices"] == selected,
            "reuse identity, scope, or coverage mismatch")
    require(progress == {k: v for k, v in record.items()
                         if k not in ("object_members", "source_count", "staged_shard_indices")},
            "reuse progress differs from completed staging")
    source = record["source"]
    artifact_record(source, request["artifacts"]["source"], "gpath-source", None)
    require(source["plan_sha256"] == PLAN_SHA
            and source["zip_members"] == {"source.tar.gz": {
                "bytes": 10332372, "sha256": "da10ef4ae9071343273b2a80b772706567c9f0817128febad55e8d1bea5960bc"}},
            "source tar/plan binding mismatch")
    source_members = source["tar_members"]
    require(set(source_members) == {n + ".lean" for n in plan["sources"]} | {"plan.json"}
            and all(short_member(v, True) for v in source_members.values()),
            "source member coverage mismatch")
    for name, value in plan["sources"].items():
        require(source_members[name + ".lean"]["sha256"] == value, "source hash differs from plan")
    plan_raw = bundle.get(prefix + "original-plan.json")
    require(source_members["plan.json"] == {"bytes": len(plan_raw), "sha256": sha(plan_raw)},
            "source plan member binding mismatch")
    require([r["index"] for r in record["shards"]] == selected,
            "historical shard record order mismatch")
    old_objects = {}
    manifest_bindings = {}
    for old in record["shards"]:
        index = old["index"]
        pin = next(p for p in request["artifacts"]["shards"] if p["index"] == index)
        artifact_record(old, pin, "gpath-real-" + str(index), index)
        expected = ["GPRealBase"] + ["GPReal" + n for n in plan["shards"][index]]
        expected_set = set(expected)
        identity = {"event": OLD_EVENT, "run": OLD_RUN, "plan": PLAN_SHA,
                    "kind": "real", "shard": index, "compiler": VERSION}
        require(old["historical_identity"] == identity
                and old["expected_module_postorder"] == expected
                and old["historical_stdout_bytes_included"] is False
                and old["historical_stdout_binding"] == "output_sha256 is retained; stdout artifacts are separate",
                "historical shard identity/coverage mismatch")
        require(set(old["zip_members"]) == {"real.tar.gz"}
                and short_member(old["zip_members"]["real.tar.gz"], True),
                "historical inner archive binding mismatch")
        manifest_raw = bundle.get(prefix + "original-shard-" + str(index) + "-manifest.json")
        manifest = json_read(manifest_raw)
        require(set(manifest) == {"event", "run", "compiler", "plan", "kind", "shard", "checks", "objects"}
                and all(manifest[k] == v for k, v in identity.items()),
                "original manifest identity mismatch")
        checks = manifest["checks"]
        require(set(checks) == expected_set, "historical compile coverage mismatch")
        for name in expected:
            check = checks[name]
            require(set(check) == {"exit", "source_sha256", "output_sha256"}
                    and type(check["exit"]) is int and check["exit"] == 0
                    and check["source_sha256"] == plan["sources"][name]
                    and digest(check["output_sha256"]), "historical compile binding mismatch")
        members = old["tar_members"]
        require(all(short_member(v, True) for v in members.values())
                and members.get("manifest.json") == {"bytes": len(manifest_raw), "sha256": sha(manifest_raw)},
                "historical manifest/member binding mismatch")
        objects = {n: v for n, v in members.items() if n != "manifest.json"}
        require(manifest["objects"] == {n: v["sha256"] for n, v in objects.items()}
                and {n[:-6] for n in objects if n.endswith(".olean")} == expected_set,
                "historical object hash/primary coverage mismatch")
        require(all(any(n.endswith(s) and n[:-len(s)] in expected_set for s in SUFFIXES)
                    for n in objects), "unexpected historical object family")
        duplicates = sorted(set(objects) & set(old_objects))
        require(old["duplicate_base_byte_equal"] == duplicates
                and all(n in {"GPRealBase" + s for s in SUFFIXES} for n in duplicates),
                "duplicate base comparison record mismatch")
        for name, value in objects.items():
            require(name not in old_objects or old_objects[name] == value,
                    "base object binding differs between shards")
            old_objects[name] = value
        manifest_bindings[str(index)] = binding(manifest_raw)
    require(record["object_members"] == old_objects, "staged old object coverage/bindings mismatch")
    return record, old_objects, manifest_bindings


def proof(bundle, pins, request, runtime, runtime_raw):
    root = "gpath-evidence"
    outcome = bundle.obj(root + "/result.json")
    plan_raw = bundle.get(root + "/reuse/original-plan.json")
    plan = validate_plan(plan_raw)
    index = bundle.spec["index"]
    selected = list(range(12)) if index is None else [index]
    reused, old_objects, manifests = reuse_record(bundle, request, selected, plan)
    require(outcome["schema_version"] == 1 and outcome["session_id"] == SESSION
            and outcome["source_commit"] == SOURCE_SHA and outcome["workflow_commit"] == EVENT_SHA
            and outcome["run_id"] == str(RUN_ID) and outcome["run_attempt"] == str(ATTEMPT)
            and outcome["request"] == REQUEST_BINDING and outcome["runtime"] == binding(runtime_raw)
            and outcome["compiler_version"] == VERSION and outcome["scope"] == SCOPE
            and outcome["verification_kind"] == "explicit_module_kernel_replay"
            and outcome["mathlib_import_trust"] == TRUST and outcome["authenticated_reuse"] == reused,
            "proof result identity/scope/runtime mismatch")
    require(outcome["mode"] == bundle.spec["mode"] and outcome["index"] == index,
            "proof shard/mode mismatch")
    time_fields(outcome)
    if index is None:
        modules = ["GPReal" + n for n in plan["final"]] + [m["module"] for m in request["new_modules"]]
        status = "donor_and_support_composition_pass"
    else:
        modules = ["GPRealBase"] + ["GPReal" + n for n in plan["shards"][index]]
        status = "kernel_shard_pass"
    require(outcome["status"] == status and outcome["kernel_modules"] == modules,
            "recorded proof gate/complete module order mismatch")
    progress = bundle.obj(root + "/progress.json")
    expected_progress = {k: v for k, v in outcome.items() if k not in ("ended_at_utc", "theorem_axioms")}
    expected_progress["status"] = "running"
    require(progress == expected_progress, "proof progress disagrees with final record")
    compiler, checker = runtime["compiler"], runtime["checker"]
    temp = str(PurePosixPath(runtime["formal_directory"]).parent)
    objects = temp + "/gpath-work/reuse/reuse-objects"
    require(outcome["effective_lean_path"] == objects + ":" + runtime["vars"]["LEAN_PATH"],
            "effective private object lookup mismatch")
    recs = commands(bundle, root)
    out, err = command_matches(recs[0], "compiler-version", [compiler, "--version"], objects, 1800)
    require(out == (VERSION + "\n").encode() and not err, "proof compiler version output mismatch")
    bindings = bundle.obj(root + "/object-bindings.json")
    require(set(bindings) == set(modules), "checked object family coverage mismatch")
    for module in modules:
        family = bindings[module]
        require(isinstance(family, dict) and ".olean" in family and set(family) <= set(SUFFIXES)
                and all(valid_binding(v, True) for v in family.values())
                and (".olean.private" not in family or ".olean.server" in family),
                "invalid checked object family binding")
        if index is not None:
            expected = {s: old_objects[module + s] for s in SUFFIXES if module + s in old_objects}
            require(set(family) == set(expected)
                    and all({k: family[s][k] for k in ("bytes", "sha256")} == v
                            for s, v in expected.items()), "kernel object differs from authenticated old object")
    strict = [compiler, "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true",
              "-s", "131072"]
    def kernel(row, module):
        out, err = command_matches(row, "kernel-" + module, [checker, "--verbose", module],
                                   objects, request["timeouts"]["kernel_seconds"])
        require(out.splitlines() == [("replaying " + module).encode()] and not err,
                "normal kernel replay marker or stderr mismatch")
    compiled_bindings = []
    if index is None:
        require(len(recs) == 2 * len(modules) + 2 == 198, "final command coverage mismatch")
        require([m["module"] for m in outcome["compiled_modules"]] == modules,
                "compiled module coverage mismatch")
        new_specs = {m["module"]: m for m in request["new_modules"]}
        for n, module in enumerate(modules):
            relative = module_relative(module)
            data = bundle.get(root + "/compiled-sources/" + relative + ".lean")
            expected_sha = plan["sources"].get(module) if module not in new_specs else new_specs[module]["sha256"]
            require(sha(data) == expected_sha, "compiled source digest mismatch")
            if module in new_specs:
                require(len(data) == new_specs[module]["bytes"], "new source byte length mismatch")
            require(outcome["compiled_modules"][n] == {"module": module, "source": binding(data)},
                    "compiled source binding differs from included bytes")
            out, err = command_matches(
                recs[1 + 2 * n], "compile-" + module,
                strict + ["-o", relative + ".olean", relative + ".lean"],
                objects, request["timeouts"]["compile_seconds"])
            require(not out and not err, "strict compilation had nonempty raw streams")
            kernel(recs[2 + 2 * n], module)
            compiled_bindings.append({"module": module, "source": binding(data)})
        names = request["theorems"]
        audit = "import E128Session941d.GPathAdapter\n\n" + "".join(
            "#check " + name + "\n#print axioms " + name + "\n" for name in names)
        require(bundle.get(root + "/FreshImportAudit.lean") == audit.encode(),
                "exact fresh audit source mismatch")
        out, err = command_matches(recs[-1], "fresh-import-and-axioms",
                                   strict + ["FreshImportAudit.lean"], objects,
                                   request["timeouts"]["compile_seconds"])
        require(not err and not re.search(rb"\b(?:error|warning):|sorryAx", out),
                "fresh audit diagnostics")
        text = out.decode("utf-8")
        axioms = {}
        for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            require(name not in axioms, "duplicate named final axiom report")
            parsed = [x.strip() for x in values.split(",") if x.strip()]
            require(len(parsed) == len(set(parsed)) and set(parsed) <= set(pins["allowed_axioms"]),
                    "unapproved or repeated axiom")
            axioms[name] = parsed
        for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
            require(name not in axioms, "duplicate named axiom-free report")
            axioms[name] = []
        require(set(axioms) == set(names) and len(axioms) == 5 and outcome["theorem_axioms"] == axioms,
                "five exact final axiom reports mismatch")
    else:
        require(len(recs) == len(modules) + 1 and outcome["compiled_modules"] == []
                and "theorem_axioms" not in outcome, "unexpected shard compilation/audit")
        for row, module in zip(recs[1:], modules):
            kernel(row, module)
        axioms = None
    return {
        "status": status, "mode": bundle.spec["mode"], "index": index,
        "source_commit": SOURCE_SHA, "plan_sha256": PLAN_SHA,
        "kernel_modules": modules, "kernel_count": len(modules),
        "compiled_modules": compiled_bindings, "compile_count": len(compiled_bindings),
        "command_count": len(recs), "theorem_axioms": axioms,
        "original_manifest_bindings": manifests,
        "result_binding": binding(bundle.get(root + "/result.json")),
        "object_bindings_file": binding(bundle.get(root + "/object-bindings.json")),
        "fresh_stdout_binding": binding(recs[-1][1]) if index is None else None,
    }, plan_raw, manifests


def run_metadata(context):
    main, repair = context["proof_run"], context["repair_run"]
    for run, run_id, head, conclusion, path in (
        (main, RUN_ID, EVENT_SHA, "failure", ".github/workflows/erdos128-gpath-session-941d.yml"),
        (repair, REPAIR_RUN, REPAIR_SHA, "success", ".github/workflows/erdos128-gpath-archive-session-941d.yml"),
    ):
        require(run["id"] == run_id and run["run_attempt"] == 1 and run["head_sha"] == head
                and run["status"] == "completed" and run["conclusion"] == conclusion
                and run["event"] == "push" and run["path"] == path
                and run["head_branch"] == BRANCH and run["repository"]["id"] == REPOSITORY_ID
                and run["head_repository"]["id"] == REPOSITORY_ID, "workflow attempt identity mismatch")
    jobs = context["proof_jobs"]
    require(jobs["total_count"] == len(jobs["jobs"]) == 14, "unexpected proof workflow job count")
    by_name = {j["name"]: j for j in jobs["jobs"]}
    expected = {"final", "persist-historical"} | {"shard (" + str(i) + ")" for i in range(12)}
    require(set(by_name) == expected and len(by_name) == 14, "workflow job name coverage mismatch")
    for spec in ARTIFACTS:
        name = "final" if spec["index"] is None else "shard (" + str(spec["index"]) + ")"
        j = by_name[name]
        require(j["id"] == spec["job_id"] and j["run_id"] == RUN_ID and j["run_attempt"] == 1
                and j["head_sha"] == EVENT_SHA and j["status"] == "completed"
                and j["conclusion"] == "success"
                and all(s["conclusion"] == "success" for s in j["steps"]),
                "proof job or step did not pass")
    ancillary = by_name["persist-historical"]
    require(ancillary["id"] == 151448566288 and ancillary["status"] == "completed"
            and ancillary["conclusion"] == "failure", "ancillary failure provenance changed")
    repair_jobs = context["repair_jobs"]
    require(repair_jobs["total_count"] == len(repair_jobs["jobs"]) == 1,
            "repair job coverage mismatch")
    repaired = repair_jobs["jobs"][0]
    require(repaired["id"] == 151453002413 and repaired["name"] == "persist-historical"
            and repaired["run_id"] == REPAIR_RUN and repaired["run_attempt"] == 1
            and repaired["head_sha"] == REPAIR_SHA and repaired["status"] == "completed"
            and repaired["conclusion"] == "success"
            and all(s["conclusion"] == "success" for s in repaired["steps"]),
            "separate archival repair did not pass")
    keys = ("id", "run_attempt", "head_sha", "head_branch", "path", "event", "status", "conclusion")
    job_keys = ("id", "name", "status", "conclusion", "started_at", "completed_at")
    return {
        "proof_workflow": {k: main[k] for k in keys},
        "proof_jobs": [{k: by_name[n][k] for k in job_keys} for n in sorted(expected - {"persist-historical"})],
        "ancillary_archive_failure": {k: ancillary[k] for k in job_keys},
        "separate_successful_archive_repair": {
            "workflow": {k: repair[k] for k in keys}, "job": {k: repaired[k] for k in job_keys}},
    }


def validate_all(payloads, context):
    pins, request = control_inputs()
    provenance = run_metadata(context)
    require(set(payloads) == {s["id"] for s in ARTIFACTS}, "exact thirteen ZIP payloads required")
    artifacts = []
    plan_bytes = None
    original_manifests = {}
    kernel_owners = {}
    total_commands = 0
    for spec in ARTIFACTS:
        bundle = Bundle(spec, payloads[spec["id"]])
        bundle.indexes()
        runtime, runtime_raw, env_summary = environment(bundle, pins)
        proof_summary, plan_raw, manifests = proof(bundle, pins, request, runtime, runtime_raw)
        require(plan_bytes is None or plan_bytes == plan_raw, "original plan bytes differ between jobs")
        plan_bytes = plan_raw
        for index, value in manifests.items():
            require(index not in original_manifests or original_manifests[index] == value,
                    "original shard manifest differs between shard/final job")
            original_manifests[index] = value
        for module in proof_summary["kernel_modules"]:
            kernel_owners.setdefault(module, []).append(spec["name"])
        bundle.finish()
        total_commands += env_summary["commands"] + proof_summary["command_count"]
        artifacts.append({
            **spec, "zip_binding": binding(payloads[spec["id"]]),
            "member_bindings": bundle.members, "environment": env_summary, "proof": proof_summary,
        })
    duplicates = {n: owners for n, owners in kernel_owners.items() if len(owners) > 1}
    require(set(duplicates) == {"GPRealBase"} and len(duplicates["GPRealBase"]) == 12
            and len(kernel_owners) == 1463 and len(original_manifests) == 12,
            "combined custom-module coverage mismatch")
    require(sum(a["proof"]["kernel_count"] for a in artifacts) == 1474
            and sum(a["proof"]["compile_count"] for a in artifacts) == 98
            and total_commands == 1833, "combined command totals mismatch")
    return {
        "schema_version": 1, "session_id": SESSION,
        "status": "VALIDATED_RECORDED_DONOR_AND_SUPPORT_GATE",
        "scope": SCOPE, "registered_erdos128_closed": False,
        "new_lean_or_kernel_execution_by_archiver": False,
        "verification_kind": "explicit_module_kernel_replay", "mathlib_import_trust": TRUST,
        "source_commit": SOURCE_SHA, "reviewed_control_commit": CONTROL_SHA,
        "plan_sha256": PLAN_SHA, "request_binding": REQUEST_BINDING, "pins_binding": PIN_BINDING,
        "compiler_version": VERSION, "allowed_axioms": pins["allowed_axioms"],
        "theorem_axioms": artifacts[-1]["proof"]["theorem_axioms"],
        "counts": {"proof_artifacts": 13, "commands_with_bound_raw_streams": total_commands,
                   "strict_compilations": 98, "kernel_invocations": 1474,
                   "unique_custom_modules": 1463, "shared_base_invocations": 12,
                   "fresh_import_axiom_audits": 1},
        "artifact_bytes": sum(s["size"] for s in ARTIFACTS),
        "object_evidence_note": "Object files are bound by recorded hashes; the proof ZIPs contain receipts and sources, not compiled object bytes. Historical objects were authenticated by the reviewed staging helper, and all custom modules were explicitly replayed by the recorded gate.",
        "provenance": provenance, "artifacts": artifacts,
    }
