#!/usr/bin/env python3
"""Resume immutable PR path reconstruction with retained commit objects and Merkle trees."""
import argparse
import ast
import hashlib
from dataclasses import asdict
import gzip
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import time
from types import SimpleNamespace

UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"

AUDITOR_REVISION = "2e2b268cd66510936e654b2d7e81a4f3a8140c61"
AUDITOR_PATH = "research/math-fleet/workers/w68/open-batch-index/audit.py"
AUDITOR_BLOB = "829158c3752505aff5120728dc1cf8564b4a4d7a"
PUBLISHER_BLOB = "9af5ea5447c6e3c3bed880c7656fbfb2f06a9144"


def load_census_cache(repository):
    """Load four exact read-only definitions from the authenticated frozen audit."""
    def git(*arguments):
        return subprocess.run(
            ["git", "-C", str(repository), *arguments], check=True,
            capture_output=True, timeout=30).stdout

    if git("rev-parse", "HEAD").decode("ascii").strip() != AUDITOR_REVISION:
        raise ValueError("wrong frozen auditor checkout")

    sources = {}
    bindings = {}
    for path, expected in ((AUDITOR_PATH, AUDITOR_BLOB),
                           ("tools/oma_publish.py", PUBLISHER_BLOB)):
        raw = (repository / path).read_bytes()
        oid = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        if oid != expected or raw != git("show", AUDITOR_REVISION + ":" + path):
            raise ValueError("changed frozen auditor dependency: " + path)
        sources[path] = raw.decode("utf-8")
        bindings[path] = {"git_blob": oid, "sha256": hashlib.sha256(raw).hexdigest()}

    publisher = ast.parse(sources["tools/oma_publish.py"], filename="tools/oma_publish.py")
    assignments = [
        node for node in publisher.body
        if isinstance(node, ast.Assign) and len(node.targets) == 1
        and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "GIT_SHA"
    ]
    if len(assignments) != 1:
        raise ValueError("missing or ambiguous pinned GIT_SHA declaration")
    value = assignments[0].value
    if (not isinstance(value, ast.Call) or not isinstance(value.func, ast.Attribute)
            or not isinstance(value.func.value, ast.Name) or value.func.value.id != "re"
            or value.func.attr != "compile" or len(value.args) != 1 or value.keywords):
        raise ValueError("unsupported pinned GIT_SHA dependency")
    pattern = ast.literal_eval(value.args[0])
    if not isinstance(pattern, str):
        raise ValueError("pinned GIT_SHA pattern is not a string")

    text = sources[AUDITOR_PATH]
    tree = ast.parse(text, filename=AUDITOR_PATH)
    names = ("stamp", "packed", "version", "Cache")
    definitions = []
    definition_hashes = {}
    for name in names:
        nodes = [node for node in tree.body
                 if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name == name]
        if len(nodes) != 1 or nodes[0].decorator_list:
            raise ValueError("missing or changed pinned cache definition: " + name)
        original = ast.get_source_segment(text, nodes[0])
        if original is None:
            raise ValueError("unavailable pinned cache source: " + name)
        definitions.append(original)
        definition_hashes[name] = hashlib.sha256(original.encode("utf-8")).hexdigest()

    namespace = {
        "__name__": "verified_w68_audit",
        "json": json, "sqlite3": sqlite3, "time": time,
        "oma": SimpleNamespace(GIT_SHA=re.compile(pattern)),
    }
    # Only these unchanged definitions execute. The publishing module is never imported.
    exec(compile("\n\n".join(definitions) + "\n", AUDITOR_PATH, "exec"), namespace)
    result = SimpleNamespace(**{name: namespace[name] for name in names})
    result.source_bindings = {
        "revision": AUDITOR_REVISION, "files": bindings,
        "definitions_sha256": definition_hashes,
        "globals": ["__name__", "json", "sqlite3", "time", "oma.GIT_SHA"],
        "git_sha_pattern": pattern,
    }
    return result


def load(name):
    path = Path(__file__).with_name(name + ".py")
    spec = importlib.util.spec_from_file_location("w251_" + name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def init_repo(path):
    if not (path / "HEAD").exists():
        subprocess.run(["git", "init", "-q", "--bare", str(path)], check=True)


def fetch_headers(repo, wants, process_runner, depth=None, timeout=180):
    if not wants:
        return
    command = ["git", "-C", str(repo), "-c", "protocol.version=2",
               "-c", "remote.source.url=" + UPSTREAM,
               "-c", "remote.source.promisor=true",
               "-c", "remote.source.partialCloneFilter=tree:0",
               "fetch", "-q", "--no-tags", "--no-write-fetch-head",
               "--no-auto-maintenance", "--no-prune", "--recurse-submodules=no",
               "--filter=tree:0", "--refmap="]
    if depth is not None:
        command.append("--depth=" + str(depth))
    command.extend(["--stdin", "source"])
    result = process_runner(command, input=("\n".join(sorted(wants)) + "\n").encode("ascii"),
                            timeout=timeout)
    result.check_returncode()


def authenticate_pair(h, headers, canonical, repo, base, head):
    """Require closed raw ancestry before native merge-base reads."""
    h.check_oid(base)
    h.check_oid(head)
    if base not in canonical.reachable:
        return asdict(h.certify_linear_tip(base, head, headers, max_head=128))
    seen = set()
    stack = [head]
    while stack:
        current = stack.pop()
        if current in canonical.reachable or current in seen:
            continue
        if len(seen) >= 2048:
            raise h.Unavailable("head ancestry has not closed within the pass budget")
        seen.add(current)
        stack.extend(headers.read(current).parents)
    bases = h.native_git(repo, "merge-base", "--all", base, head, timeout=30).decode("ascii").split()
    if len(bases) != 1:
        raise h.Unavailable("nonunique merge base")
    common = h.check_oid(bases[0])
    # Both reachable graphs were authenticated above, including every missing-parent edge.
    return {"base": base, "head": head, "merge_base": common,
            "merge_base_tree": headers.read(common).tree, "head_tree": headers.read(head).tree,
            "ahead": None, "method": "authenticated-closed-graph-native-merge-base"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("auditor", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--minutes", type=float, default=140)
    parser.add_argument("--max-commits", type=int, default=500000)
    args = parser.parse_args()
    if args.minutes <= 0 or args.out.exists():
        raise ValueError("positive time budget and fresh output directory required")
    index, guard, headers_api, merkle = (load(n) for n in
        ("index", "verify_empty_paths", "native_headers", "merkle_paths"))
    audit = load_census_cache(args.auditor)
    source = json.loads((args.source / "summary.json").read_text())
    for name in guard.INPUTS:
        if guard.digest(args.source / name) != source["sha256"][name]:
            raise ValueError("source file checksum differs: " + name)
    if source["upstream"] != index.UPSTREAM or not source["all_base_branches"]:
        raise ValueError("wrong source cohort")
    rows = {}
    for row in guard.rows(args.source / "current-roster.jsonl.gz"):
        number, _, _ = audit.version(row)
        if number in rows:
            raise ValueError("duplicate source PR")
        rows[number] = row
    if len(rows) != source["listed"]:
        raise ValueError("source roster count differs")
    args.out.mkdir()
    (args.out / "auditor-bindings.json").write_text(
        json.dumps(audit.source_bindings, indent=2, sort_keys=True) + "\n",
        encoding="utf-8", newline="\n")
    shutil.copy2(args.source / "cache.sqlite", args.out / "cache.sqlite")
    cache = audit.Cache(args.out / "cache.sqlite")
    # Earlier empty GraphQL observations lack a native tree certificate. Keep only
    # the empty results produced by this authenticated controller in prior archives.
    with cache.db:
        cache.db.execute("""DELETE FROM files_v1
            WHERE paths='[]' AND NOT EXISTS (
                SELECT 1 FROM receipts_v1 r
                WHERE r.pr=files_v1.pr AND r.base=files_v1.base AND r.head=files_v1.head
                AND r.method='git-authenticated-merkle' AND length(r.merge_base)=40)""")
        cache.db.execute("""DELETE FROM receipts_v1
            WHERE NOT EXISTS (SELECT 1 FROM files_v1 f
                WHERE f.pr=receipts_v1.pr AND f.base=receipts_v1.base AND f.head=receipts_v1.head)""")
    errors = {}
    counters = dict(source["counters"])
    counters.pop("pause", None)
    counters["resumed_from_run"] = source["run"]
    progress = {"source_run": source["run"], "source_summary_sha256": guard.digest(args.source / "summary.json"),
                "canonical": None, "canonical_commits": 0, "attempted": 0, "newly_verified": 0,
                "native_failures": 0, "header_fetches": 0, "tree_stats": {}, "next_pr": 0}
    state_file = args.source / "native-progress.json"
    old_progress = json.loads(state_file.read_text()) if state_file.exists() else {}
    progress["next_pr"] = old_progress.get("next_pr", 0)
    store = args.out / "native-objects"
    prior_store = args.source / "native-objects"
    if prior_store.exists():
        shutil.copytree(prior_store, store)
    else:
        store.mkdir()
    header_repo, view = store / "headers.git", store / "view.git"
    for path in (header_repo, view):
        init_repo(path)
    alternate = view / "objects/info/alternates"
    alternate.parent.mkdir(parents=True, exist_ok=True)
    alternate.write_bytes(((header_repo / "objects").resolve().as_posix() + "\n").encode("utf-8"))
    if (view / "shallow").exists():
        raise ValueError("native view must have no shallow boundary")
    deadline = time.monotonic() + args.minutes * 60
    receipt_path = args.out / "new-native-certificates.jsonl"
    readers = headers_api.GitHeaders(view)
    certificates = receipt_path.open("w", encoding="utf-8", newline="\n")
    def checkpoint():
        (args.out / "native-progress.json").write_text(json.dumps(progress, indent=2) + "\n")
        index.emit(args.out, cache.db, rows, source["cursor"], source["membership_scan_finished"],
                   "final", errors, counters)
        certificates.flush()
    try:
        canonical_oid = old_progress.get("canonical")
        if canonical_oid is None:
            refs = subprocess.run(["git", "ls-remote", "--refs", UPSTREAM, "refs/heads/main"],
                                  check=True, capture_output=True, timeout=45).stdout.decode().split()
            if len(refs) != 2 or refs[1] != "refs/heads/main":
                raise ValueError("missing canonical main identity")
            canonical_oid = headers_api.check_oid(refs[0])
        progress["canonical"] = canonical_oid
        # These objects must form a complete raw-parent closure. Fetch failure leaves the
        # positive objects available for a later pass and never establishes completeness.
        for attempt in range(4):
            try:
                canonical = headers_api.build_base(canonical_oid, readers, max_commits=args.max_commits)
                break
            except headers_api.MissingHeader as error:
                if attempt == 3:
                    raise
                readers.close()
                # The absent parent is an exact immutable want, even if the retained
                # header store previously marked a descendant as shallow.
                fetch_headers(header_repo, {error.oid}, merkle.run_process,
                              timeout=max(1, min(210, int(deadline - time.monotonic()))))
                progress["header_fetches"] += 1
        progress["canonical_commits"] = len(canonical.reachable)
        print(json.dumps({"canonical": canonical.tip, "authenticated_commits": len(canonical.reachable)}),
              flush=True)
        pending = [r for _, r in sorted(rows.items()) if cache.get(r) is None]
        start = next((i for i, row in enumerate(pending) if row["number"] >= progress["next_pr"]), 0)
        pending = pending[start:] + pending[:start]
        for offset in range(0, len(pending), 96):
            if time.monotonic() >= deadline:
                counters["pause"] = "native path pass time budget reached"
                break
            batch = pending[offset:offset+96]
            progress["next_pr"] = batch[-1]["number"] + 1
            progress["attempted"] += len(batch)
            unresolved = {r["number"]:r for r in batch}
            certified = {}
            for attempt in range(4):
                missing = set()
                for number, row in list(unresolved.items()):
                    if time.monotonic() >= deadline:
                        break
                    try:
                        cert = authenticate_pair(headers_api, readers, canonical, view,
                                                 row["baseRefOid"], row["headRefOid"])
                        certified[number] = cert
                        del unresolved[number]
                        errors.pop(number, None)
                    except headers_api.MissingHeader as error:
                        missing.add(error.oid)
                        errors[number] = str(error)
                    except headers_api.Unavailable as error:
                        errors[number] = str(error)[:240]
                        del unresolved[number]
                if not missing or attempt == 3 or time.monotonic() >= deadline:
                    break
                readers.close()
                try:
                    fetch_headers(header_repo, missing, merkle.run_process, depth=1,
                                  timeout=max(1, min(120, int(deadline - time.monotonic()))))
                except (OSError, subprocess.SubprocessError) as error:
                    print("bounded head fetch incomplete: " + type(error).__name__, flush=True)
                progress["header_fetches"] += 1
            pairs = {number:(cert["merge_base_tree"], cert["head_tree"]) for number, cert in certified.items()}
            if pairs and time.monotonic() < deadline:
                compared = merkle.compare_tree_pairs(view, UPSTREAM, pairs, batch_size=64,
                                                     stats=progress["tree_stats"], deadline=deadline)
                for number, result in compared.items():
                    if result.paths is None:
                        errors[number] = "; ".join(result.errors)[:240]
                        continue
                    row, cert = rows[number], certified[number]
                    cache.put(dict(row, changedFiles=None), set(result.paths),
                              method="git-authenticated-merkle", merge_base=cert["merge_base"],
                              commits=cert["ahead"])
                    certificate = {"pr":number, **cert, "path_count":len(result.paths),
                                   "method":"git-authenticated-merkle",
                                   "canonical_closure": canonical.tip}
                    certificates.write(json.dumps(certificate, sort_keys=True) + "\n")
                    progress["newly_verified"] += 1
                    errors.pop(number, None)
            progress["native_failures"] = len(errors)
            print(json.dumps({"attempted":progress["attempted"], "verified":progress["newly_verified"],
                              "next_pr":progress["next_pr"], "elapsed_minutes":
                              round((args.minutes * 60 - max(0, deadline-time.monotonic()))/60, 2)}), flush=True)
            checkpoint()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        counters["pause"] = type(error).__name__ + ": " + str(error)[:300]
    finally:
        readers.close()
        checkpoint()
        certificates.close()
        cache.db.close()
    print(json.dumps(progress, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
