#!/usr/bin/env python3
"""Exact full original D2 source transport; never a theorem checker.

Adapted from session82f0 materialize.py blob be29cfdc2027a8ce3db72e185827a81705f7e6f1.
The Git tree/overlay implementation is retained. Scope is session46fb's 1272-leaf
empty-seed oriented core. Derive is read-only. Materialize --write writes only
verified content-addressed objects and never moves a ref, index or checkout.
"""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import sys

sys.dont_write_bytecode = True
CONTROL = "verification/erdos128/session-46fb/shards/full-d2"
LEAVES, GROUPS, SHARDS = 1272, 40, 24
SEED = []
DOMAIN_BINDING = "6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"
MAX_ARCHIVE = 64 * 1024 * 1024
MAX_EXPANDED = 128 * 1024 * 1024
COMPLETE_PACKET = {
    "path": CONTROL + "/generated/complete-packet.json",
    "bytes": 9083267,
    "sha256": "ca9e3d85f17b712eb56b81abf87957a4c91475f86789dcc8daba40faa1f3826b",
    "git_blob": "4e2baf66e2fb77306bfcb15c211aad0af32df17b",
}

def require(value, message):
    if not value:
        raise ValueError(message)


def git_hash(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(), "git_blob": git_hash("blob", data)}


def require_binding(data, expected):
    actual = binding(data)
    for key in ("bytes", "sha256", "git_blob"):
        require(actual[key] == expected[key], "Exact input binding mismatch: " + key)


def safe_path(path):
    require(isinstance(path, str) and path and "\\" not in path and ":" not in path, "Invalid repository path")
    require(not PurePosixPath(path).is_absolute() and all(x not in ("", ".", "..") for x in path.split("/")),
            "Noncanonical or escaping repository path")
    return path


class Git:
    def __init__(self, repo):
        self.repo = Path(repo).resolve()
        self.cache = {}

    def run(self, *args, data=None):
        process = subprocess.run(["git", *args], cwd=self.repo, input=data,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(process.returncode == 0, "Git command failed: " + " ".join(args) + "\n" + process.stderr.decode(errors="replace"))
        return process.stdout

    def object(self, kind, oid):
        require(re.fullmatch(r"[0-9a-f]{40}", oid), "Invalid Git object ID")
        key = (kind, oid)
        if key not in self.cache:
            raw = self.run("cat-file", kind, oid)
            require(git_hash(kind, raw) == oid, "Git object bytes do not match their expected identity")
            self.cache[key] = raw
        return self.cache[key]

    def file(self, commit, path):
        return self.run("show", commit + ":" + safe_path(path))

    def write_object(self, kind, data):
        expected = git_hash(kind, data)
        actual = self.run("hash-object", "-t", kind, "-w", "--stdin", data=data).decode().strip()
        require(actual == expected, "Git wrote a different content-addressed object")
        return actual


def parse_tree(data):
    entries, offset = {}, 0
    while offset < len(data):
        split = data.index(b" ", offset)
        zero = data.index(b"\0", split + 1)
        mode, name = data[offset:split], data[split + 1:zero]
        require(mode in (b"40000", b"100644", b"100755", b"120000", b"160000"), "Unsupported base tree mode")
        require(name and b"/" not in name and name not in (b".", b"..") and name not in entries,
                "Invalid or duplicate base tree entry")
        raw_id = data[zero + 1:zero + 21]
        require(len(raw_id) == 20, "Truncated Git tree")
        entries[name] = (mode, raw_id.hex())
        offset = zero + 21
    require(serialize_tree(entries) == data, "Base tree does not round-trip in canonical Git ordering")
    return entries


def serialize_tree(entries):
    order = sorted(entries, key=lambda n: n + (b"/" if entries[n][0] == b"40000" else b""))
    return b"".join(entries[name][0] + b" " + name + b"\0" + bytes.fromhex(entries[name][1]) for name in order)


def classify_entry(entry):
    path = safe_path(entry["path"])
    lean = re.fullmatch(r"lemmas/E128Session46fb/D2Full(Common|Root|Result|Leaf([0-9]{4})|Group([0-9]{4}))\.lean", path)
    if lean:
        suffix = lean[1]
        require(entry.get("module") == "E128Session46fb.D2Full" + suffix, "Generated module/path mismatch")
        if lean[2] is not None:
            kind, index = "leaf", int(lean[2])
            require(0 <= index < LEAVES and entry.get("leaf_id") == index, "Leaf identity differs")
        elif lean[3] is not None:
            kind, index = "group", int(lean[3])
            require(0 <= index < GROUPS and entry.get("group_id") == index, "Group identity differs")
        else:
            kind, index = suffix.lower(), 0
        require(entry.get("kind") == kind, "Generated source kind differs")
    else:
        match = re.fullmatch(re.escape(CONTROL) + r"/(contracts|specs)/(s([0-9]{2})|assembly)\.(lean|json)", path)
        if match:
            category, role, number, extension = match.groups()
            require((category, extension) in (("contracts", "lean"), ("specs", "json")), "Control member suffix differs")
            require(number is None or 0 <= int(number) < SHARDS, "Invalid shard control member")
            kind, index = category, role
        else:
            require(path.startswith(CONTROL + "/generated/") and not path.endswith(".lean"), "Archive member outside explicit source/evidence scopes")
            require("module" not in entry, "Data member cannot introduce a module")
            kind, index = "data", path
    if path == COMPLETE_PACKET["path"]:
        require(kind == "data" and all(entry.get(key) == value for key, value in COMPLETE_PACKET.items()),
                "Complete packet must match its independently authenticated immutable bytes")
    else:
        require(type(entry.get("bytes")) is int and 0 < entry["bytes"] <= 4 * 1024 * 1024, "Member size bound")
    if lean:
        require(entry["bytes"] <= 524288, "Generated Lean module size bound")
    require(re.fullmatch(r"[a-f0-9]{40}", entry.get("git_blob", "")) and
            re.fullmatch(r"[a-f0-9]{64}", entry.get("sha256", "")), "Invalid member digest")
    return kind, index


def archive_members(archive, entries):
    seen = set()
    class BoundedGzip:
        def __init__(self):
            self.stream = gzip.GzipFile(fileobj=io.BytesIO(archive))
            self.remaining = MAX_EXPANDED + 16 * 1024 * 1024
        def read(self, size=-1):
            if size < 0 or size > self.remaining + 1:
                size = self.remaining + 1
            data = self.stream.read(size)
            self.remaining -= len(data)
            require(self.remaining >= 0, "Expanded tar stream exceeded bounded source budget")
            return data
        def close(self):
            self.stream.close()
    bounded = BoundedGzip()
    with tarfile.open(fileobj=bounded, mode="r|") as stream:
        for member in stream:
            path = safe_path(member.name)
            require(member.isreg() and not member.pax_headers and not member.sparse and member.mode == 0o644,
                    "Archive member must be an ordinary deterministic source file")
            require(member.uid == member.gid == member.mtime == 0 and not member.uname and not member.gname,
                    "Archive metadata is not the frozen deterministic form")
            require(path in entries and path not in seen, "Missing, extra or duplicate source member")
            seen.add(path)
            entry = entries[path]
            require(member.size == entry["bytes"], "Archive source size mismatch")
            source = stream.extractfile(member)
            require(source is not None, "Unreadable source member")
            data = source.read(member.size + 1)
            require_binding(data, {"bytes": entry["bytes"], "sha256": entry["sha256"], "git_blob": entry["git_blob"]})
            yield path, data
    require(seen == set(entries), "Archive omitted one or more exact source members")


def overlay(git, root_id, replacements):
    trie = {}
    for path, oid in replacements.items():
        cursor = trie
        parts = path.split("/")
        for part in parts[:-1]:
            cursor = cursor.setdefault(part.encode(), {})
        require(parts[-1].encode() not in cursor, "Duplicate overlay path")
        cursor[parts[-1].encode()] = oid
    created, existing = [], []
    def descend(oid, node, path):
        base = parse_tree(git.object("tree", oid)) if oid is not None else {}
        current = dict(base)
        for name, change in node.items():
            full = path + name.decode()
            old = base.get(name)
            if isinstance(change, dict):
                require(old is None or old[0] == b"40000", "Generated path traverses a non-tree entry")
                child = descend(old[1] if old else None, change, full + "/")
                current[name] = (b"40000", child)
            else:
                if old is not None:
                    require(old == (b"100644", change), "Existing generated source would be replaced or change mode")
                    existing.append({"path": full, "git_blob": change})
                current[name] = (b"100644", change)
        raw = serialize_tree(current)
        result = git_hash("tree", raw)
        created.append({"path": path.rstrip("/"), "sha": result, "bytes": raw})
        return result
    result = descend(root_id, trie, "")
    return result, created, existing


def repository_state(git):
    index_path = Path(git.run("rev-parse", "--git-path", "index").decode().strip())
    if not index_path.is_absolute():
        index_path = git.repo / index_path
    return {"head": git.run("rev-parse", "HEAD").decode().strip(),
            "refs_sha256": hashlib.sha256(git.run("for-each-ref", "--format=%(refname) %(objectname)")).hexdigest(),
            "index_sha256": hashlib.sha256(index_path.read_bytes()).hexdigest() if index_path.exists() else None,
            "tracked_diff_sha256": hashlib.sha256(git.run("diff-files", "--raw")).hexdigest()}


def strict_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    def bad(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad)


def decode_manifest(raw):
    if raw.startswith(b"\x1f\x8b"):
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as stream:
            decoded = stream.read(8 * 1024 * 1024 + 1)
    else:
        decoded = raw
    require(len(decoded) <= 8 * 1024 * 1024, "Decoded manifest bound")
    manifest = strict_json(decoded)
    require(manifest.get("scope") == "full_d2_core" and
            manifest.get("seed_path") == SEED and manifest.get("domain_binding") == DOMAIN_BINDING,
            "Exact empty-seed full D2 scope required")
    require(manifest.get("leaf_count") == LEAVES and manifest.get("group_count") == GROUPS and
            manifest.get("branch_count") == LEAVES - 1, "Exact complete D2 tree counts required")
    files = manifest.get("files")
    require(type(files) is list and LEAVES + GROUPS + 3 + 50 <= len(files) <= 4096, "Source manifest count bound")
    entries = {}
    coverage = {k: set() for k in ("leaf", "group", "root", "result", "common", "contracts", "specs", "data")}
    for entry in files:
        kind, index = classify_entry(entry)
        require(entry["path"] not in entries and index not in coverage[kind], "Duplicate member identity")
        coverage[kind].add(index)
        entries[entry["path"]] = entry
    require(coverage["leaf"] == set(range(LEAVES)) and coverage["group"] == set(range(GROUPS)) and
            coverage["root"] == {0} and coverage["common"] == {0} and coverage["result"] == {0}, "Generated module coverage differs")
    roles = {f"s{i:02d}" for i in range(SHARDS)} | {"assembly"}
    require(coverage["contracts"] == roles and coverage["specs"] == roles, "Shard/final contract and spec coverage differs")
    total = sum(x["bytes"] for x in entries.values())
    require(total <= MAX_EXPANDED, "Total expanded source budget")
    return manifest, decoded, entries, total


def inspect_archive(git, base, archive_entry, manifest_entry):
    require(re.fullmatch(r"[a-f0-9]{40}", base), "Immutable source base required")
    commit_raw = git.object("commit", base)
    tree = commit_raw.split(b"\n", 1)[0].decode().removeprefix("tree ")
    parse_tree(git.object("tree", tree))
    for entry in (archive_entry, manifest_entry):
        require(safe_path(entry["path"]).startswith(CONTROL + "/source/"), "Archive/manifest must be in owned source transport")
    archive = git.file(base, archive_entry["path"])
    require_binding(archive, archive_entry)
    require(0 < len(archive) <= MAX_ARCHIVE, "Compressed source budget")
    compressed_manifest = git.file(base, manifest_entry["path"])
    require_binding(compressed_manifest, manifest_entry)
    manifest, decoded, entries, total = decode_manifest(compressed_manifest)
    count = sum(1 for _ in archive_members(archive, entries))
    require(count == len(entries), "Archive/source inventory differs")
    derived_tree, trees, existing = overlay(git, tree, {p: e["git_blob"] for p, e in entries.items()})
    return {"base_tree": tree, "archive_raw": archive, "manifest_raw": compressed_manifest,
            "decoded": decoded, "entries": entries, "total": total, "count": count,
            "derived_tree": derived_tree, "trees": trees, "existing": existing}


def write_new(path, raw):
    path = Path(path)
    require(not path.exists() and not path.is_symlink(), "Refuse to overwrite output")
    with path.open("xb") as stream:
        stream.write(raw)


def serialized(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode()


def derive(args):
    git = Git(args.repository)
    before = repository_state(git)
    out = Path(args.output).resolve()
    require(not out.is_relative_to(git.repo) and not out.exists(), "New external derivation directory required")
    archive_raw = git.file(args.base, safe_path(args.archive_path))
    manifest_raw = git.file(args.base, safe_path(args.manifest_path))
    archive_entry = {"path": args.archive_path, **binding(archive_raw)}
    manifest_entry = {"path": args.manifest_path, **binding(manifest_raw)}
    require(archive_entry["sha256"] == args.archive_sha256 and manifest_entry["sha256"] == args.manifest_sha256,
            "Explicit archive/manifest SHA256 differs")
    facts = inspect_archive(git, args.base, archive_entry, manifest_entry)
    # Deterministic internal transport commit; never a published proof milestone.
    payload = ("tree " + facts["derived_tree"] + "\nparent " + args.base +
        "\nauthor Session 46fb verifier <swarm-verifier@users.noreply.github.com> 0 +0000" +
        "\ncommitter Session 46fb verifier <swarm-verifier@users.noreply.github.com> 0 +0000" +
        "\n\n[problem-Erdos128.erdos_128][sess-20261214-0605-46fb] checkpoint: exact full D2 source transport; no proof acceptance\n").encode()
    payload_binding = {"path": CONTROL + "/source/commit-payload.txt", **binding(payload)}
    request = {"schema_version": 1, "kind": "E128_D2_FULL_ARCHIVE_SOURCE_COMMIT",
        "scope": "full_d2_core", "seed_path": SEED, "domain_binding": DOMAIN_BINDING,
        "base_commit": args.base, "base_tree": facts["base_tree"], "archive": archive_entry,
        "manifest": manifest_entry, "decoded_manifest": binding(facts["decoded"]),
        "generated_sources": facts["count"], "leaves": LEAVES, "groups": GROUPS, "shards": SHARDS,
        "total_source_bytes": facts["total"], "derived_tree": facts["derived_tree"],
        "derived_commit": git_hash("commit", payload), "commit_payload": payload_binding,
        "existing_sources_preserved": facts["existing"],
        "Lean_acceptance": False, "full_D2_donor_proved": False, "registered_stock_verdict": None}
    require(repository_state(git) == before, "Read-only derivation changed repository state")
    out.mkdir(parents=False)
    write_new(out / "request.json", serialized(request))
    write_new(out / "commit-payload.txt", payload)
    write_new(out / "derivation.json", serialized({"status": "READ_ONLY_SOURCE_DERIVATION",
        "request": binding(serialized(request)), "materializer": binding(Path(__file__).read_bytes()),
        "source_members": facts["count"], "repository_state_before": before,
        "repository_state_after": before, "no_git_objects_written": True}))
    print(json.dumps({"derived_commit": request["derived_commit"], "derived_tree": request["derived_tree"],
                      "source_members": facts["count"], "Lean_acceptance": False}))


def materialize(args):
    git = Git(args.repository)
    request_path = Path(args.request).resolve()
    output_path = Path(args.output).resolve()
    require(request_path.is_relative_to(git.repo) and not output_path.is_relative_to(git.repo),
            "Control request must be internal and report external")
    raw = request_path.read_bytes()
    request = strict_json(raw)
    require(request.get("schema_version") == 1 and request.get("kind") == "E128_D2_FULL_ARCHIVE_SOURCE_COMMIT",
            "Wrong source request schema")
    require(request.get("scope") == "full_d2_core" and request.get("seed_path") == SEED and
            request.get("domain_binding") == DOMAIN_BINDING, "Wrong full D2 source scope")
    require((request["leaves"], request["groups"], request["shards"]) == (LEAVES, GROUPS, SHARDS),
            "Source partition counts differ")
    require(request.get("Lean_acceptance") is False and request.get("full_D2_donor_proved") is False and
            request.get("registered_stock_verdict") is None, "Source transport cannot carry proof acceptance")
    before = repository_state(git)
    payload_path = git.repo / safe_path(request["commit_payload"]["path"])
    require(request["commit_payload"]["path"] == CONTROL + "/source/commit-payload.txt", "Payload scope")
    payload = payload_path.read_bytes()
    require_binding(payload, request["commit_payload"])
    if args.write:
        for path in (request_path, Path(__file__).resolve(), payload_path):
            require(path.is_relative_to(git.repo) and
                    git.file(before["head"], path.relative_to(git.repo).as_posix()) == path.read_bytes(),
                    "Write mode requires immutable committed control bytes")
    facts = inspect_archive(git, request["base_commit"], request["archive"], request["manifest"])
    for key, actual in (("base_tree", facts["base_tree"]), ("derived_tree", facts["derived_tree"]),
                        ("generated_sources", facts["count"]), ("total_source_bytes", facts["total"]),
                        ("existing_sources_preserved", facts["existing"]),
                        ("decoded_manifest", binding(facts["decoded"]))):
        require(request[key] == actual, "Source derivation differs: " + key)
    headers = payload.split(b"\n\n", 1)[0].splitlines()
    require(len(headers) == 4 and headers[0] == b"tree " + facts["derived_tree"].encode() and
            headers[1] == b"parent " + request["base_commit"].encode() and headers[2].startswith(b"author ") and
            headers[3].startswith(b"committer "), "Source commit header differs")
    derived_commit = git_hash("commit", payload)
    require(derived_commit == request["derived_commit"], "Source commit hash differs")
    if args.write:
        for _, data in archive_members(facts["archive_raw"], facts["entries"]):
            git.write_object("blob", data)
        for tree in facts["trees"]:
            require(git.write_object("tree", tree["bytes"]) == tree["sha"], "Subtree readback differs")
        require(git.write_object("commit", payload) == derived_commit, "Commit write differs")
        require(git.object("commit", derived_commit) == payload, "Commit readback differs")
        require(git.run("rev-parse", derived_commit + "^{tree}").decode().strip() == facts["derived_tree"],
                "Materialized source tree differs")
    after = repository_state(git)
    require(before == after, "Source transport changed a ref, HEAD, index or tracked worktree")
    report = {"schema_version": 1, "status": "VERIFIED_GIT_OBJECTS_MATERIALIZED" if args.write else "READ_ONLY_DERIVATION_VERIFIED",
        "scope": "full_d2_core", "seed_path": SEED, "control_commit": before["head"],
        "materializer": binding(Path(__file__).read_bytes()), "request": binding(raw),
        "commit_payload": binding(payload), "base_commit": request["base_commit"],
        "base_tree": facts["base_tree"], "derived_tree": facts["derived_tree"], "derived_commit": derived_commit,
        "archive": binding(facts["archive_raw"]), "compressed_manifest": binding(facts["manifest_raw"]),
        "decoded_manifest": binding(facts["decoded"]), "verified_source_members": facts["count"],
        "new_source_paths": facts["count"] - len(facts["existing"]),
        "existing_sources_preserved": facts["existing"], "total_source_bytes": facts["total"],
        "repository_state_before": before, "repository_state_after": after,
        "wrote_only_content_addressed_git_objects": bool(args.write),
        "remote_ref_or_commit_created": False, "lean_compilation_performed": False,
        "mathematical_or_stock_acceptance": False}
    write_new(output_path, serialized(report))
    print(json.dumps({k: report[k] for k in ("status", "derived_tree", "derived_commit", "verified_source_members", "lean_compilation_performed")}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    p = sub.add_parser("derive")
    for key in ("repository", "base", "archive-path", "archive-sha256", "manifest-path", "manifest-sha256", "output"):
        p.add_argument("--" + key, required=True)
    p = sub.add_parser("materialize")
    for key in ("repository", "request", "output"):
        p.add_argument("--" + key, required=True)
    p.add_argument("--write", action="store_true")
    args = parser.parse_args()
    (derive if args.action == "derive" else materialize)(args)


if __name__ == "__main__":
    main()

