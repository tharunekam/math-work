#!/usr/bin/env python3
"""Verify or materialize an exact archived source commit without moving refs.

Default mode is read-only.  --write writes only verified Git blob/tree/commit
objects; it never checks out sources, updates an index, or updates a branch.
This is source transport, never a Lean or mathematical acceptance check.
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
PREFIX = "lemmas/E128Session82f0/FullExplicit/Baseline/"
MODULE_PREFIX = "E128Session82f0.FullExplicit.Baseline."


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
    require(path.startswith(PREFIX), "Archive attempts to replace outside the exact generated namespace")
    suffix = path[len(PREFIX):]
    leaf = re.fullmatch(r"Cell([0-9]{4})\.lean", suffix)
    group = re.fullmatch(r"Branches/Group([0-9]{3})\.lean", suffix)
    if leaf:
        require(0 <= int(leaf[1]) < 1694 and entry["kind"] == "leaf" and entry["leaf_index"] == int(leaf[1]),
                "Invalid leaf identity")
        kind, index = "leaf", int(leaf[1])
    elif group:
        require(0 <= int(group[1]) < 55 and entry["kind"] == "assembly", "Invalid group identity")
        kind, index = "group", int(group[1])
    else:
        require(suffix == "Assembly.lean" and entry["kind"] == "assembly", "Unexpected generated source path")
        kind, index = "root", 0
    require(entry["module"] == MODULE_PREFIX + suffix[:-5].replace("/", "."), "Path/module mapping mismatch")
    require(isinstance(entry["bytes"], int) and 0 < entry["bytes"] <= 128_000, "Source member size out of bounds")
    require(re.fullmatch(r"[a-f0-9]{40}", entry["git_blob_sha1"]) and
            re.fullmatch(r"[a-f0-9]{64}", entry["sha256"]), "Invalid source digest")
    return kind, index


def archive_members(archive, entries):
    seen = set()
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r|gz") as stream:
        for member in stream:
            path = safe_path(member.name)
            require(member.isreg() and not member.pax_headers and member.mode == 0o644,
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
            require_binding(data, {"bytes": entry["bytes"], "sha256": entry["sha256"], "git_blob": entry["git_blob_sha1"]})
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--request", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    git = Git(args.repository)
    request_path = Path(args.request).resolve()
    require(request_path.is_relative_to(git.repo), "Materialization request is outside the owned checkout")
    output_path = Path(args.output).resolve()
    require(not output_path.is_relative_to(git.repo), "Reports must be written outside the source checkout")
    request_raw = request_path.read_bytes()
    request = json.loads(request_raw)
    require(request["schema_version"] == 1 and request["kind"] == "E128_EXACT_ARCHIVE_SOURCE_COMMIT", "Wrong materialization schema")
    require(request["generated_sources"] == 1750 and request["leaves"] == 1694 and request["groups"] == 55,
            "Wrong exact full source coverage")
    before = repository_state(git)
    if args.write:
        for path in (request_path, Path(__file__).resolve()):
            require(git.file(before["head"], path.relative_to(git.repo).as_posix()) == path.read_bytes(),
                    "Write mode requires immutable committed control bytes")
    base = request["base_commit"]
    require(re.fullmatch(r"[a-f0-9]{40}", base), "Invalid immutable base commit")
    base_commit = git.object("commit", base)
    base_tree = base_commit.split(b"\n", 1)[0].decode().removeprefix("tree ")
    require(base_tree == request["base_tree"], "Frozen base tree mismatch")
    parse_tree(git.object("tree", base_tree))
    archive = git.file(base, request["archive"]["path"])
    require_binding(archive, request["archive"])
    require(len(archive) < 10_000_000, "Archive exceeds the reviewed source budget")
    compressed_manifest = git.file(base, request["manifest"]["path"])
    require_binding(compressed_manifest, request["manifest"])
    manifest_raw = gzip.decompress(compressed_manifest)
    require(len(manifest_raw) == request["decoded_manifest"]["bytes"] and
            hashlib.sha256(manifest_raw).hexdigest() == request["decoded_manifest"]["sha256"], "Decoded manifest mismatch")
    require(len(manifest_raw) < 5_000_000, "Decoded manifest exceeds the reviewed budget")
    manifest = json.loads(manifest_raw)
    require(manifest["mode"] == "full" and manifest["alpha"] == "2/5" and manifest["orientation"] == [],
            "Wrong donor/threshold/orientation scope")
    require(manifest["leaf_count"] == 1694 and manifest["assembly_module_count"] == 56, "Wrong generated module counts")
    entries, coverage = {}, {"leaf": set(), "group": set(), "root": set()}
    for entry in manifest["files"]:
        kind, index = classify_entry(entry)
        require(entry["path"] not in entries and index not in coverage[kind], "Duplicate source identity")
        coverage[kind].add(index)
        entries[entry["path"]] = entry
    require(coverage == {"leaf": set(range(1694)), "group": set(range(55)), "root": {0}}, "Incomplete exact source coverage")
    require(sum(e["bytes"] for e in entries.values()) == request["total_source_bytes"] == 18_967_957,
            "Full source byte inventory mismatch")
    replacements = {p: e["git_blob_sha1"] for p, e in entries.items()}
    derived_tree, trees, existing = overlay(git, base_tree, replacements)
    require(derived_tree == request["derived_tree"], "Derived tree differs from the independent frozen oracle")
    require({e["path"] for e in existing} == {PREFIX + "Cell0028.lean", PREFIX + "Cell0029.lean"},
            "Unexpected existing generated source set")
    existing_ids = {e["path"]: e["git_blob"] for e in existing}
    count = 0
    for path, data in archive_members(archive, entries):
        count += 1
        if path in existing_ids:
            require(git.object("blob", existing_ids[path]) == data, "Existing source bytes differ from the archive")
    require(count == 1750, "Wrong verified archive member count")
    payload_path = (git.repo / safe_path(request["commit_payload"]["path"])).resolve()
    require(payload_path.is_relative_to(git.repo), "Commit payload resolves outside the owned checkout")
    payload = payload_path.read_bytes()
    require_binding(payload, request["commit_payload"])
    if args.write:
        require(git.file(before["head"], payload_path.relative_to(git.repo).as_posix()) == payload,
                "Write mode requires the frozen committed payload")
    headers = payload.split(b"\n\n", 1)[0].splitlines()
    require(len(headers) == 4 and headers[0] == b"tree " + derived_tree.encode() and
            headers[1] == b"parent " + base.encode() and headers[2].startswith(b"author ") and
            headers[3].startswith(b"committer "), "Unexpected derived commit header structure")
    derived_commit = git_hash("commit", payload)
    require(derived_commit == request["derived_commit"], "Derived commit differs from its frozen expected identity")
    if args.write:
        # All archive, tree, payload and existing-path checks finish before the first write.
        for _, data in archive_members(archive, entries):
            git.write_object("blob", data)
        for tree in trees:
            require(git.write_object("tree", tree["bytes"]) == tree["sha"], "Written subtree mismatch")
        require(git.write_object("commit", payload) == derived_commit, "Written derived commit mismatch")
        require(git.object("commit", derived_commit) == payload, "Derived commit readback mismatch")
        require(git.run("rev-parse", derived_commit + "^{tree}").decode().strip() == derived_tree, "Derived tree readback mismatch")
    after = repository_state(git)
    require(after == before, "Ref, HEAD, index, or tracked working-tree state changed")
    report = {"status": "VERIFIED_GIT_OBJECTS_MATERIALIZED" if args.write else "READ_ONLY_DERIVATION_VERIFIED",
              "control_commit": before["head"],
              "materializer": binding(Path(__file__).read_bytes()),
              "request": binding(request_raw), "base_commit": base, "base_tree": base_tree,
              "derived_tree": derived_tree, "derived_commit": derived_commit, "commit_payload": binding(payload),
              "archive": binding(archive), "compressed_manifest": binding(compressed_manifest),
              "decoded_manifest": {"bytes": len(manifest_raw), "sha256": hashlib.sha256(manifest_raw).hexdigest()},
              "verified_source_members": count, "new_source_paths": count - len(existing),
              "existing_sources_preserved": existing, "total_source_bytes": request["total_source_bytes"],
              "derived_subtrees": [{"path": t["path"], "sha": t["sha"], "bytes": len(t["bytes"])} for t in trees],
              "repository_state_before": before, "repository_state_after": after,
              "wrote_only_content_addressed_git_objects": bool(args.write), "remote_ref_or_commit_created": False,
              "lean_compilation_performed": False, "mathematical_or_stock_acceptance": False}
    output_path.write_bytes((json.dumps(report, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps({k: report[k] for k in ("status", "derived_tree", "derived_commit", "verified_source_members", "lean_compilation_performed")}))


if __name__ == "__main__":
    main()
