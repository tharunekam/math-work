"""Fill the immutable Git-tree gaps in the W68 687(i)/BSD eligibility archive."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import tempfile
import urllib.request
import zipfile

ARCHIVES = {
    "baseline": (15917524506, "247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91"),
    "partial": (15922534840, "dcaf385da1b29bd2c0d1ac304e4e6c874325e79d7a538139670008e915b4bce8"),
}
TARGETS = ("Erdos687.erdos_687.parts.i", "wp-birch-and-swinnerton-dyer-conjecture")
TAGS = tuple(b" " + name.encode() + b"." for name in TARGETS)
KINDS = ("proofs", "reductions")
OWNERS = ("lefttosolve2", "tharunekam")


def run(args, cwd=None, stdin=None, check=True):
    return subprocess.run(args, cwd=cwd, input=stdin, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=check, timeout=250)


def load_archives(work):
    databases = {}
    for label, (identifier, digest) in ARCHIVES.items():
        output = work / (label + ".zip")
        if not output.exists():
            url = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{identifier}/zip"
            auth = os.environ.get("GITHUB_TOKEN")
            if auth:
                # The GitHub CLI follows the artifact redirect without forwarding
                # API authorization to the separately signed storage endpoint.
                endpoint = f"repos/tharunekam/math-work/actions/artifacts/{identifier}/zip"
                with output.open("wb") as target:
                    subprocess.run(["gh", "api", endpoint], stdout=target, check=True,
                                   timeout=150, env={**os.environ, "GH_TOKEN": auth})
            else:
                url = f"https://nightly.link/tharunekam/math-work/actions/artifacts/{identifier}.zip"
                request = urllib.request.Request(url, headers={"User-Agent": "math-fleet-audit"})
                with urllib.request.urlopen(request, timeout=90) as response, output.open("wb") as target:
                    shutil.copyfileobj(response, target)
        if hashlib.sha256(output.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Archive digest mismatch for {label}")
        with zipfile.ZipFile(output) as archive:
            dbfile = work / (label + ".sqlite")
            dbfile.write_bytes(archive.read("cache.sqlite"))
        databases[label] = sqlite3.connect(dbfile)
    return databases


def tree_entries(raw):
    pos = 0
    while pos < len(raw):
        sep = raw.index(b" ", pos)
        end = raw.index(b"\0", sep + 1)
        if end + 21 > len(raw):
            raise ValueError("Truncated Git tree")
        yield raw[pos:sep], raw[sep + 1:end], raw[end + 1:end + 21].hex()
        pos = end + 21


def root_paths(raw):
    result = {}
    for mode, name, child in tree_entries(raw):
        if name in (b"proofs", b"reductions", b"statements"):
            label = name.decode()
            if label in result:
                raise ValueError(f"Duplicate Git path {label}")
            result[label] = [mode.decode(), child]
    return result


def matches(raw, kind):
    if not any(tag in raw for tag in TAGS):
        return []
    result = []
    for mode, name, child in tree_entries(raw):
        if any(name.startswith(tag[1:]) for tag in TAGS) and name.endswith(b".lean"):
            result.append([kind + "/" + name.decode(), mode.decode(), child])
    return result


def fetch(repo, owner, group):
    url = f"https://github.com/{owner}/open-math-agents.git"
    result = run(["git", "-c", "pack.threads=1", "-c", "core.deltaBaseCacheLimit=32m",
                  "-c", "protocol.version=2", "-c", "fetch.negotiationAlgorithm=noop",
                  "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
                  "--recurse-submodules=no", "--filter=tree:0", "--stdin", url],
                 stdin=("\n".join(group) + "\n").encode(), cwd=repo, check=False)
    if result.returncode:
        print("fetch status", owner, result.returncode, result.stderr.decode(errors="replace")[-180:], flush=True)


def inspect_group(kind, group):
    found = {}
    for owner in OWNERS:
        remaining = sorted(set(group) - found.keys())
        if not remaining:
            break
        with tempfile.TemporaryDirectory() as temp:
            run(["git", "init", "-q", "--bare", temp])
            run(["git", "config", "remote.origin.promisor", "true"], cwd=temp)
            run(["git", "config", "remote.origin.partialclonefilter", "tree:0"], cwd=temp)
            fetch(temp, owner, remaining)
            environment = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
            with subprocess.Popen(["git", "-c", "core.deltaBaseCacheLimit=24m", "cat-file", "--batch"], cwd=temp, env=environment,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:
                for oid in remaining:
                    reader.stdin.write(oid.encode() + b"\n")
                    reader.stdin.flush()
                    fields = reader.stdout.readline().split()
                    if fields == [oid.encode(), b"missing"]:
                        continue
                    if len(fields) != 3 or fields[0] != oid.encode() or fields[1] != b"tree":
                        raise ValueError(f"Unexpected object header {fields}")
                    size = int(fields[2])
                    raw = reader.stdout.read(size)
                    if len(raw) != size or reader.stdout.read(1) != b"\n":
                        raise ValueError("Truncated cat-file stream")
                    digest = hashlib.sha1(b"tree " + str(size).encode() + b"\0")
                    digest.update(raw)
                    if digest.hexdigest() != oid:
                        raise ValueError(f"Wrong Git tree identity {oid}")
                    found[oid] = root_paths(raw) if kind == "root" else matches(raw, kind)
                reader.stdin.close()
    return found


def choose(ids, index, shards):
    return sorted(oid for oid in ids if int(oid[:8], 16) % shards == index)


def scan(kind, ids, dest, group_size):
    all_found = {}
    with dest.open("w") as evidence:
        for start in range(0, len(ids), group_size):
            group = ids[start:start + group_size]
            found = inspect_group(kind, group)
            for oid, value in found.items():
                evidence.write(json.dumps([oid, value], separators=(",", ":")) + "\n")
                if (kind != "root" and value):
                    print("EXACT TARGET PATH", oid, value, flush=True)
            evidence.flush()
            all_found.update(found)
            print(kind, start + len(group), "/", len(ids), "missing", len(group)-len(found), flush=True)
    return all_found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=int)
    parser.add_argument("--shards", required=True, type=int)
    parser.add_argument("--group", type=int, default=192)
    parser.add_argument("--input", type=Path, default=Path("input"))
    parser.add_argument("--output", type=Path, default=Path("evidence"))
    args = parser.parse_args()
    if not 0 <= args.index < args.shards:
        parser.error("Invalid shard")
    args.input.mkdir(parents=True, exist_ok=True)
    args.output.mkdir(parents=True, exist_ok=True)
    databases = load_archives(args.input)
    baseline = dict(databases["baseline"].execute("SELECT oid,proofs FROM roots"))
    partial = databases["partial"]
    cached = {kind: {oid: json.loads(data) for oid, data in partial.execute(
        "SELECT oid,data FROM trees WHERE kind=?", (kind,))} for kind in ("root", *KINDS)}
    if len(baseline) != 60866 or len(cached["root"]) != 60706:
        raise ValueError("Historical root inventory differs from its reported size")
    # Hashing assigns each root or directory to exactly one primary shard.
    missing_roots = choose(set(baseline) - cached["root"].keys(), args.index, args.shards)
    roots = scan("root", missing_roots, args.output / "roots.jsonl", args.group)
    required = {
        "proofs": {oid for oid in baseline.values() if oid},
        "reductions": {v["reductions"] for v in cached["root"].values() if v["reductions"]},
    }
    if len(required["proofs"] - cached["proofs"].keys()) != 33198:
        raise ValueError("Unexpected number of untested proof directories")
    unresolved = {"root": sorted(set(missing_roots)-roots.keys())}
    hits = {}
    coverage = {"root": len(roots)}
    non_directories = []
    differences = []
    for kind in KINDS:
        current_ids = set(choose(required[kind]-cached[kind].keys(), args.index, args.shards))
        # Newly discovered directories from this shard's initially missing roots are
        # this shard's own responsibility, even when their hash belongs to another shard.
        for root, dirs in roots.items():
            if kind not in dirs:
                if kind == "proofs" and baseline[root]:
                    differences.append([root, "baseline_proofs_missing", baseline[root]])
                continue
            mode, child = dirs[kind]
            if int(mode, 8) != 0o40000:
                non_directories.append([root, kind, mode, child])
                continue
            if kind == "proofs" and baseline[root] != child:
                differences.append([root, "baseline_proofs_mismatch", baseline[root], child])
            if child not in cached[kind] and (kind == "reductions" or child not in required[kind]):
                current_ids.add(child)
        ordered = sorted(current_ids)
        result = scan(kind, ordered, args.output / (kind + ".jsonl"), args.group)
        coverage[kind] = len(result)
        unresolved[kind] = sorted(current_ids-result.keys())
        for oid, paths in result.items():
            if paths:
                hits[kind + "/" + oid] = paths
        for oid, data in cached[kind].items():
            related = {path: entry for path,entry in data.items()
                       if any(path.startswith(kind + "/" + target + ".") for target in TARGETS)}
            if related:
                hits[kind + "/historical/" + oid] = related
    digest = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(args.output.glob("*.jsonl"))}
    summary = {"targets": TARGETS, "shard": args.index, "shards": args.shards,
               "input_artifacts": ARCHIVES, "tested": coverage,
               "unresolved": unresolved, "non_directory_entries": non_directories,
               "baseline_disagreements": differences, "exact_hits": hits, "evidence_sha256": digest}
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, separators=(",", ":")), flush=True)
    return int(any(unresolved.values()) or bool(differences))


if __name__ == "__main__":
    raise SystemExit(main())
