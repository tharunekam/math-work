"""Authenticate and stage the immutable W9061605 Grötzsch real-proof artifacts.

This module does not certify Lean objects. It preserves the source/old-output
bindings so a separate pinned Lean/kernel driver can validate the full closure.
No historical warnings-as-errors or fresh-kernel acceptance is inferred here.

Public API:
    stage(source_spec, shard_specs, root_dir, evidence_dir, *, keep_archives=False)
Specs contain repository, id, size_in_bytes, sha256; shard specs also contain
index (0..11). Paths returned in source_dir and object_dir contain only fully
authenticated members. GH_TOKEN is used only for GitHub's artifact API and is
removed before every redirect. Signed download URLs and tokens are not logged.

Original mathematics/emitter: W9061605, with W160/W17/graph-author attribution
as recorded in the source repository. Artifact reuse: sess-20261214-0559-941d.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import tarfile
import tempfile
from typing import Any, BinaryIO
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "tharunekam/math-work"
RUN_ID = 47996453890
EVENT_SHA = "f3cf526450479c738223ebe74b4e9262641d5741"
PLAN_SHA256 = "bee1b4bfe3f53a1c6efe602e999adccbc6034e01791b0fa15a16a019d4efe10a"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
COMPILER_VERSION = ("Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "
                    + COMPILER_COMMIT + ", Release)")
SOURCE_ID = 16238897685
SOURCE_SIZE = 10332512
SOURCE_SHA256 = "aef356bc3f74a345701da93e538f118bcf61b6b0cb3e0880f7d5894ac0e40593"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"(?:GPRealRoot[LR]*|GPRealBase|GPHeavyPath|GPathRoot[LR]*|GPathKernel)\Z")
NODE = re.compile(r"Root[LR]*\Z")
CHUNK = 1024 * 1024


class ReuseError(RuntimeError):
    """A binding, integrity, archive-shape, or transport check failed."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ReuseError(message)


def _pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def _json(raw: bytes) -> Any:
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_pairs,
                          parse_constant=lambda value: (_ for _ in ()).throw(
                              ReuseError("Non-finite JSON number")))
    except (UnicodeError, ValueError) as error:
        raise ReuseError("Malformed UTF-8 JSON") from None


def _sha(path: Path) -> str:
    require(path.is_file() and not path.is_symlink(), "Expected a regular local file")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            digest.update(block)
    return digest.hexdigest()


def _copy_hash(source: BinaryIO, target: BinaryIO, limit: int,
               expected_size: int | None = None) -> dict[str, Any]:
    digest = hashlib.sha256()
    count = 0
    while True:
        block = source.read(CHUNK)
        if not block:
            break
        count += len(block)
        require(count <= limit, "Archive/member exceeds its size bound")
        target.write(block)
        digest.update(block)
    if expected_size is not None:
        require(count == expected_size, "Archive/member length mismatch")
    return {"bytes": count, "sha256": digest.hexdigest()}


def _same_bytes(left: Path, right: Path) -> bool:
    if left.stat().st_size != right.stat().st_size:
        return False
    with left.open("rb") as a, right.open("rb") as b:
        while True:
            x, y = a.read(CHUNK), b.read(CHUNK)
            if x != y:
                return False
            if not x:
                return True


def _write_bytes(path: Path, raw: bytes) -> None:
    require(not path.is_symlink(), "Refusing a symlink output")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".evidence-", delete=False) as stream:
        temp = Path(stream.name)
        stream.write(raw)
    try:
        os.replace(temp, path)
    finally:
        if temp.exists():
            temp.unlink()


def _write_json(path: Path, value: Any) -> None:
    _write_bytes(path, (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode())


def _directory(path: Path, *, empty: bool = False) -> Path:
    require(not path.is_symlink(), "Refusing a symlink directory")
    path.mkdir(parents=True, exist_ok=True)
    require(path.is_dir(), "Expected a directory")
    if empty:
        require(not any(path.iterdir()), "Staging destination must be empty")
    return path


class _NoCredentialRedirect(urllib.request.HTTPRedirectHandler):
    """Never copy an Authorization header, including back to api.github.com."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        require(parsed.scheme == "https" and bool(parsed.hostname)
                and parsed.port in (None, 443) and not parsed.username
                and not parsed.password, "Unsafe artifact redirect")
        require(req.get_method() == "GET", "Unexpected artifact request method")
        safe = {
            key: value for key, value in req.headers.items()
            if key.lower() not in ("authorization", "cookie", "proxy-authorization", "host")
        }
        return urllib.request.Request(newurl, headers=safe, method="GET")


def _api_open(url: str):
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.netloc == "api.github.com"
            and parsed.path.startswith("/repos/" + REPOSITORY + "/actions/artifacts/"),
            "Unexpected artifact API origin")
    token = os.environ.get("GH_TOKEN")
    require(bool(token), "GH_TOKEN is required for the standard GitHub artifact read")
    request = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "math-work-gpath-artifact-reuse",
    })
    request.add_unredirected_header("Authorization", "Bearer " + token)
    try:
        return urllib.request.build_opener(_NoCredentialRedirect()).open(request, timeout=120)
    except urllib.error.HTTPError as error:
        raise ReuseError("GitHub artifact read failed (HTTP " + str(error.code) + ")") from None
    except (urllib.error.URLError, TimeoutError, OSError):
        raise ReuseError("GitHub artifact transport failed") from None


def _spec(spec: dict[str, Any], index: int | None) -> dict[str, Any]:
    require(isinstance(spec, dict), "Invalid artifact specification")
    require(spec.get("repository") == REPOSITORY, "Wrong artifact repository")
    require(type(spec.get("id")) is int and spec["id"] > 0, "Invalid artifact ID")
    require(type(spec.get("size_in_bytes")) is int
            and 0 < spec["size_in_bytes"] <= 1024 ** 3, "Invalid artifact size")
    require(isinstance(spec.get("sha256"), str) and bool(HEX64.fullmatch(spec["sha256"])),
            "Invalid artifact SHA-256")
    if index is None:
        require((spec["id"], spec["size_in_bytes"], spec["sha256"])
                == (SOURCE_ID, SOURCE_SIZE, SOURCE_SHA256), "Wrong immutable source artifact")
        name = "gpath-source"
    else:
        require(type(index) is int and 0 <= index < 12 and spec.get("index") == index,
                "Invalid real-shard index")
        name = "gpath-real-" + str(index)
    return {key: spec[key] for key in ("repository", "id", "size_in_bytes", "sha256")} | {
        "name": name, "index": index,
    }


def _download(spec: dict[str, Any], downloads: Path) -> tuple[Path, dict[str, Any]]:
    """Bind the pin to current GitHub metadata, then stream/hash the original ZIP."""
    endpoint = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(spec["id"])
    with _api_open(endpoint) as response:
        raw = response.read(2 * CHUNK + 1)
    require(len(raw) <= 2 * CHUNK, "Oversized artifact metadata")
    metadata = _json(raw)
    require(isinstance(metadata, dict), "Malformed artifact metadata")
    for key in ("id", "name", "size_in_bytes"):
        require(metadata.get(key) == spec[key], "GitHub artifact metadata mismatch: " + key)
    require(metadata.get("digest") == "sha256:" + spec["sha256"], "GitHub API digest mismatch")
    require(metadata.get("expired") is False, "Artifact has expired")
    run = metadata.get("workflow_run", {})
    require(run.get("id") == RUN_ID and run.get("head_sha") == EVENT_SHA,
            "Artifact belongs to another workflow source/run")
    target = downloads / (str(spec["id"]) + ".zip")
    reused = target.exists()
    if reused:
        require(not target.is_symlink() and target.is_file()
                and target.stat().st_size == spec["size_in_bytes"]
                and _sha(target) == spec["sha256"], "Cached ZIP differs from its immutable pin")
    else:
        temp = None
        try:
            with tempfile.NamedTemporaryFile(dir=downloads, prefix=".download-", delete=False) as stream:
                temp = Path(stream.name)
                with _api_open(endpoint + "/zip") as response:
                    result = _copy_hash(response, stream, spec["size_in_bytes"], spec["size_in_bytes"])
            require(result["sha256"] == spec["sha256"], "Downloaded artifact SHA-256 mismatch")
            require(not target.exists() and not target.is_symlink(), "Concurrent artifact cache write")
            os.replace(temp, target)
        finally:
            if temp is not None and temp.exists():
                temp.unlink()
    evidence = {
        "spec": spec,
        "api_metadata": {key: metadata.get(key) for key in (
            "id", "name", "size_in_bytes", "digest", "expired", "created_at",
            "updated_at", "workflow_run")},
        "zip": {"bytes": spec["size_in_bytes"], "sha256": spec["sha256"]},
        "verified_cached_zip": reused,
    }
    return target, evidence


def _zip_tar(archive: Path, basename: str, destination: Path) -> dict[str, Any]:
    """Extract only the one expected regular ZIP member, hashing its full stream."""
    require(not destination.exists(), "Inner archive destination already exists")
    try:
        with zipfile.ZipFile(archive) as bundle:
            infos = bundle.infolist()
            require(len(infos) == 1, "Unexpected ZIP member count")
            info = infos[0]
            mode = info.external_attr >> 16
            require(info.filename == basename and not info.is_dir()
                    and stat.S_IFMT(mode) in (0, stat.S_IFREG)
                    and not (info.flag_bits & 1), "Unexpected or non-regular ZIP member")
            require(0 < info.file_size <= 1024 ** 3, "Oversized inner archive")
            with bundle.open(info) as source, destination.open("xb") as target:
                item = _copy_hash(source, target, 1024 ** 3, info.file_size)
    except (zipfile.BadZipFile, RuntimeError, EOFError) as error:
        if isinstance(error, ReuseError):
            raise
        raise ReuseError("Invalid ZIP stream") from None
    return {basename: item}


def _untar(archive: Path, destination: Path, allowed, *, total_limit: int,
           member_limit: int) -> dict[str, dict[str, Any]]:
    """Stream regular flat tar members. Never invoke tar.extract or a shell."""
    members = {}
    root_seen = False
    total = 0
    try:
        with tarfile.open(archive, mode="r|gz") as bundle:
            for entry in bundle:
                if entry.isdir() and entry.name in (".", "./"):
                    require(not root_seen, "Duplicate tar root entry")
                    root_seen = True
                    continue
                name = entry.name.removeprefix("./")
                require(entry.isreg() and entry.linkname == ""
                        and "/" not in name and "\\" not in name
                        and allowed(name), "Unexpected, nested, or non-regular tar member")
                require(name not in members, "Duplicate tar member")
                require(type(entry.size) is int and 0 <= entry.size <= member_limit,
                        "Oversized tar member")
                total += entry.size
                require(total <= total_limit, "Expanded archive exceeds its bound")
                target = destination / name
                require(not target.exists() and not target.is_symlink(), "Tar target already exists")
                source = bundle.extractfile(entry)
                require(source is not None, "Missing tar member stream")
                with source, target.open("xb") as output:
                    members[name] = _copy_hash(source, output, member_limit, entry.size)
    except (tarfile.TarError, EOFError, OSError):
        raise ReuseError("Invalid tar stream") from None
    return members


def _validate_plan(plan: Any) -> list[list[str]]:
    require(isinstance(plan, dict) and set(plan) == {"shards", "final", "sources", "leaves"},
            "Unexpected source-plan fields")
    require(plan["leaves"] == 727 and isinstance(plan["sources"], dict)
            and len(plan["sources"]) == 2909, "Wrong source-plan dimensions")
    require(all(MODULE.fullmatch(name) and isinstance(digest, str) and HEX64.fullmatch(digest)
                for name, digest in plan["sources"].items()), "Invalid source-plan module/hash")
    nodes = {name[len("GPReal"):] for name in plan["sources"] if name.startswith("GPRealRoot")}
    require(len(nodes) == 1453 and all(NODE.fullmatch(name) for name in nodes),
            "Wrong real-proof node set")
    expected_sources = {"GPReal" + name for name in nodes} | {"GPath" + name for name in nodes} | {
        "GPRealBase", "GPHeavyPath", "GPathKernel",
    }
    require(set(plan["sources"]) == expected_sources, "Unexpected source module")
    expected = [[] for _ in range(12)]
    final = []
    visited = set()
    cursor = 0

    def visit(name: str) -> tuple[int, int]:
        nonlocal cursor
        require(name in nodes and name not in visited, "Malformed source tree")
        visited.add(name)
        children = (name + "L" in nodes, name + "R" in nodes)
        require(children[0] == children[1], "Non-complementary source split")
        if children[0]:
            left, right = visit(name + "L"), visit(name + "R")
            first, last = left[0], right[1]
        else:
            first = last = cursor * 12 // 727
            cursor += 1
        (expected[first] if first == last else final).append(name)
        return first, last

    visit("Root")
    require(cursor == 727 and visited == nodes
            and plan["shards"] == expected and plan["final"] == final,
            "Shard postorder/coverage differs from the original construction")
    return [["GPRealBase"] + ["GPReal" + node for node in shard] for shard in expected]


def _source(archive: Path, destination: Path, scratch: Path) -> tuple[dict, dict]:
    inner = scratch / "source.tar.gz"
    zip_members = _zip_tar(archive, "source.tar.gz", inner)
    extracted = _directory(scratch / "source", empty=True)
    members = _untar(
        inner, extracted,
        lambda name: name == "plan.json" or
        (name.endswith(".lean") and MODULE.fullmatch(name[:-5])),
        total_limit=512 * 1024 ** 2, member_limit=16 * 1024 ** 2,
    )
    require("plan.json" in members and members["plan.json"]["sha256"] == PLAN_SHA256,
            "Source plan digest mismatch")
    plan = _json((extracted / "plan.json").read_bytes())
    _validate_plan(plan)
    expected = {name + ".lean" for name in plan["sources"]} | {"plan.json"}
    require(set(members) == expected, "Incomplete or extra source archive members")
    for name, digest in plan["sources"].items():
        require(members[name + ".lean"]["sha256"] == digest, "Source hash differs from plan")
    for name in sorted(members):
        os.replace(extracted / name, destination / name)
    return plan, {"zip_members": zip_members, "tar_members": members, "plan_sha256": PLAN_SHA256}


def _object_name(name: str, modules: set[str]) -> bool:
    return any(name.endswith(suffix) and name[:-len(suffix)] in modules for suffix in SUFFIXES)


def _shard(archive: Path, index: int, plan: dict, destination: Path,
           scratch: Path) -> tuple[dict, dict, bytes]:
    expected_list = _validate_plan(plan)[index]
    expected = set(expected_list)
    inner = scratch / "real.tar.gz"
    zip_members = _zip_tar(archive, "real.tar.gz", inner)
    extracted = _directory(scratch / "objects", empty=True)
    members = _untar(
        inner, extracted,
        lambda name: name == "manifest.json" or _object_name(name, expected),
        total_limit=8 * 1024 ** 3, member_limit=1024 ** 3,
    )
    require("manifest.json" in members, "Missing historical shard manifest")
    raw = (extracted / "manifest.json").read_bytes()
    manifest = _json(raw)
    require(isinstance(manifest, dict)
            and set(manifest) == {"event", "run", "compiler", "plan", "kind", "shard", "checks", "objects"},
            "Unexpected historical manifest shape")
    identity = {"event": EVENT_SHA, "run": str(RUN_ID), "plan": PLAN_SHA256,
                "kind": "real", "shard": index}
    require(all(manifest.get(key) == value for key, value in identity.items()),
            "Historical shard identity mismatch")
    compiler = manifest["compiler"]
    require(compiler == COMPILER_VERSION, "Wrong historical Lean compiler")
    checks = manifest["checks"]
    require(isinstance(checks, dict) and set(checks) == expected, "Wrong historical module coverage")
    for name in expected_list:
        check = checks[name]
        require(isinstance(check, dict)
                and set(check) == {"exit", "source_sha256", "output_sha256"}
                and type(check["exit"]) is int and check["exit"] == 0
                and check["source_sha256"] == plan["sources"][name]
                and isinstance(check["output_sha256"], str)
                and HEX64.fullmatch(check["output_sha256"]), "Invalid historical compile binding")
    objects = manifest["objects"]
    actual = {name: entry["sha256"] for name, entry in members.items() if name != "manifest.json"}
    require(isinstance(objects, dict) and objects == actual, "Historical object hashes mismatch")
    require({name[:-6] for name in actual if name.endswith(".olean")} == expected,
            "Missing or additional primary object")
    require(all(any(name.startswith(module + ".") for name in actual) for module in expected),
            "Missing object family")
    duplicate_base = []
    for name in sorted(actual):
        source, target = extracted / name, destination / name
        if target.exists() or target.is_symlink():
            require(name in {"GPRealBase" + suffix for suffix in SUFFIXES}
                    and target.is_file() and not target.is_symlink()
                    and _same_bytes(source, target), "Conflicting or non-base duplicate object")
            duplicate_base.append(name)
        else:
            os.replace(source, target)
    record = {
        "index": index, "historical_identity": {key: manifest[key] for key in identity} | {
            "compiler": compiler,
        },
        "expected_module_postorder": expected_list,
        "zip_members": zip_members, "tar_members": members,
        "duplicate_base_byte_equal": duplicate_base,
        "historical_stdout_bytes_included": False,
        "historical_stdout_binding": "output_sha256 is retained; stdout artifacts are separate",
    }
    return manifest, record, raw


def stage(source_spec: dict, shard_specs: list[dict], root_dir,
          evidence_dir, *, keep_archives: bool = False) -> dict[str, Any]:
    """Authenticate source and requested real-shard objects in a fresh staging area.

    Returns {plan, source_dir: Path, object_dir: Path, manifest: dict}.
    The caller must run its own pinned compiler/kernel gates. Sources include
    the complete original finite+real source archive to preserve its plan;
    only requested real objects are copied. No shell command is executed.
    Verified ZIPs are removed only after their complete member records and exact
    manifests have been written to evidence. Set keep_archives=True to retain them.
    """
    require(type(keep_archives) is bool, "keep_archives must be a boolean")
    root = _directory(Path(root_dir))
    evidence = _directory(Path(evidence_dir))
    downloads = _directory(root / "reuse-downloads")
    source_dir = _directory(root / "reuse-source", empty=True)
    object_dir = _directory(root / "reuse-objects", empty=True)
    source_pin = _spec(source_spec, None)
    require(isinstance(shard_specs, list) and bool(shard_specs), "Select at least one real shard")
    require(all(isinstance(spec, dict) for spec in shard_specs), "Invalid shard specification")
    shard_pins = [_spec(spec, spec.get("index")) for spec in shard_specs]
    indices = [pin["index"] for pin in shard_pins]
    require(all(index is not None for index in indices) and len(set(indices)) == len(indices),
            "Duplicate or missing shard index")
    shard_pins.sort(key=lambda pin: pin["index"])
    require(len({pin["id"] for pin in shard_pins}) == len(shard_pins), "Repeated shard artifact ID")
    result = {
        "schema": 1, "session": "sess-20261214-0559-941d",
        "status": "AUTHENTICATED_ARTIFACTS_NOT_A_NEW_LEAN_OR_KERNEL_VERDICT",
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "source": None, "shards": [],
        "keep_archives": keep_archives,
        "archive_cache_policy": ("retain_authenticated_zips" if keep_archives else
                                 "delete_after_authenticated_staging_and_evidence_write"),
    }

    def finish_archive(archive: Path, record: dict) -> None:
        # Persist the full authenticated ZIP/member record before removing bytes.
        # A cleanup failure therefore cannot destroy the only integrity receipt.
        record["zip_cache_disposition"] = "verified_pending_cleanup"
        _write_json(evidence / "reuse-progress.json", result)
        require(archive.parent == downloads and archive.is_file()
                and not archive.is_symlink(), "Unexpected ZIP cache target")
        if keep_archives:
            record["zip_cache_disposition"] = "retained"
        else:
            archive.unlink()
            record["zip_cache_disposition"] = "deleted_after_evidence_write"
        _write_json(evidence / "reuse-progress.json", result)

    source_zip, source_download = _download(source_pin, downloads)
    with tempfile.TemporaryDirectory(dir=root, prefix=".reuse-source-") as temp:
        plan, source_record = _source(source_zip, source_dir, Path(temp))
    result["source"] = source_download | source_record
    _write_bytes(evidence / "original-plan.json", (source_dir / "plan.json").read_bytes())
    finish_archive(source_zip, result["source"])
    compiler = None
    base_family = None
    for pin in shard_pins:
        archive, download = _download(pin, downloads)
        with tempfile.TemporaryDirectory(dir=root, prefix=".reuse-shard-") as temp:
            old_manifest, record, original_raw = _shard(archive, pin["index"], plan, object_dir, Path(temp))
        if compiler is None:
            compiler = old_manifest["compiler"]
            base_family = {name: digest for name, digest in old_manifest["objects"].items()
                           if name in {"GPRealBase" + suffix for suffix in SUFFIXES}}
        require(old_manifest["compiler"] == compiler, "Mixed historical compilers")
        require({name: digest for name, digest in old_manifest["objects"].items()
                 if name in {"GPRealBase" + suffix for suffix in SUFFIXES}} == base_family,
                "Shared base object family differs between shards")
        _write_bytes(evidence / ("original-shard-" + str(pin["index"]) + "-manifest.json"), original_raw)
        result["shards"].append(download | record)
        finish_archive(archive, result["shards"][-1])
    result["object_members"] = {
        path.name: {"bytes": path.stat().st_size, "sha256": _sha(path)}
        for path in sorted(object_dir.iterdir())
    }
    result["source_count"] = len(plan["sources"])
    result["staged_shard_indices"] = sorted(indices)
    _write_json(evidence / "reuse-manifest.json", result)
    return {"plan": plan, "source_dir": source_dir, "object_dir": object_dir, "manifest": result}
