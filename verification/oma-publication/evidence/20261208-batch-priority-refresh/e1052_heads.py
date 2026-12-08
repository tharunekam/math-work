"""Check incoming paths at immutable PR heads when the complete changed-file list is unavailable."""
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("continuation", HERE / "continue.py")
continuation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(continuation)


def read_verified_archive(directory, summary, name):
    path = directory / name
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != summary["checksums"][name]:
            raise ValueError("archive checksum changed: " + name)
    with gzip.open(path, "rt") as stream:
        return [json.loads(line) for line in stream]


def existing_paths(audit, repo, head, targets):
    # An immutable head that lacks a path cannot provide any incoming source for it.
    # --full-tree with literal paths ignores unrelated files and needs no proof blobs.
    raw = audit.git(repo, ["--literal-pathspecs", "ls-tree", "-r", "-z", "--full-tree",
                          head, "--", *sorted(targets)])
    present = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, name = record.split(b"\t", 1)
        mode, kind, oid = header.decode("ascii").split()
        path = name.decode("utf-8")
        if path not in targets or path in present or not audit.oma.GIT_SHA.fullmatch(oid):
            raise ValueError("unexpected Git tree record")
        present[path] = {"object": oid, "mode": mode, "kind": kind}
    return present


def check(audit, repo, targets, rows, cache, heads, budget):
    certificates, needed = {}, {}
    for n, pr in sorted(rows.items()):
        number, base, head = audit.version(pr)
        if number != n:
            raise ValueError("PR identity changed")
        entry = cache.get(pr)
        if entry is not None and targets.isdisjoint(json.loads(entry[1])):
            certificates[n] = {"pr": n, "base": base, "head": head, "method": "verified-changed-files-archive",
                               "checked": entry[2], "present": {}}
        else:
            needed[n] = pr
    new_heads = sorted({pr["headRefOid"] for pr in needed.values()} - heads.keys())
    errors = {}
    paused = None
    for offset in range(0, len(new_heads), 24):
        try:
            budget.check()
        except audit.Paused as stop:
            paused = str(stop)
            break
        group = new_heads[offset:offset + 24]
        args = ["-c", "protocol.version=2", "fetch", "--quiet", "--depth=1", "--filter=blob:none",
                "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--recurse-submodules=no",
                "--stdin", "origin"]
        try:
            audit.git(repo, args, data=("\n".join(group) + "\n").encode(), seconds=180)
        except (ValueError, subprocess.TimeoutExpired) as exc:
            print("E1052_HEAD_GROUP_FETCH", str(exc)[:250], flush=True)
        for head in group:
            try:
                if audit.git(repo, ["rev-parse", "--verify", head + "^{commit}"]).decode().strip() != head:
                    raise ValueError("not the advertised commit")
                heads[head] = existing_paths(audit, repo, head, targets)
            except (ValueError, subprocess.TimeoutExpired) as exc:
                errors[head] = str(exc)[:250]
        print("E1052_HEAD_TREE_PROGRESS", offset + len(group), "of", len(new_heads), "new immutable heads",
              "confirmed", len([h for h in group if h in heads]), flush=True)
    for n, pr in needed.items():
        _, base, head = audit.version(pr)
        if head in heads:
            certificates[n] = {"pr": n, "base": base, "head": head, "method": "incoming-source-at-immutable-head",
                               "present": heads[head]}
        else:
            certificates[n] = {"pr": n, "base": base, "head": head, "method": "unresolved",
                               "error": errors.get(head, paused or "head not obtained")}
    return certificates


def emit(audit, out, phase, info, certs, targets):
    with gzip.open(out / (phase + "-records.jsonl.gz"), "wt") as f:
        for n, row in sorted(certs.items()):
            f.write(audit.packed(row) + "\n")
    gaps = [n for n, row in certs.items() if row["method"] == "unresolved"]
    hits = [row for row in certs.values() if row.get("present")]
    result = {"phase": phase, "time": audit.stamp(), "full_roster": info["complete"],
              "total": len(certs), "gaps": gaps, "possible_incoming": hits,
              "targets": sorted(targets), "inventory": info, "clear": info["complete"] and not gaps and not hits}
    (out / (phase + "-summary.json")).write_text(json.dumps(result, indent=2) + "\n")
    print("E1052_EXACT_HEAD_RESULT", json.dumps({k: v for k, v in result.items()
          if k not in ("targets", "inventory")}), flush=True)
    return result


def main():
    audit = continuation.load_audit(sys.argv[1])
    directory, out = Path(sys.argv[2]), Path(sys.argv[3])
    out.mkdir(exist_ok=True)
    targets = {p for p in json.loads((HERE / "pending-targets.json").read_text())["paths"]
               if p.startswith(("proofs/Erdos1052.", "reductions/Erdos1052."))}
    assert len(targets) == 12 and sum(p.startswith("reductions/") for p in targets) == 1
    summary = json.loads((directory / "summary.json").read_text())
    assert (summary["run"], summary["status"], summary["verified"], summary["unresolved"]) == (
        "47963293417", "PARTIAL", 7099, 203)
    assert summary["source"] == "b0d74516eff034d8c0d4d6e2247601add15e1863"
    first = read_verified_archive(directory, summary, "initial-inventory.jsonl.gz")
    missing = read_verified_archive(directory, summary, "unresolved.jsonl.gz")
    assert len(first) == 8247 and len(missing) == 203 and summary["inventories"]["initial"]["complete"]
    print("E1052_SOURCE_UNRESOLVED", audit.packed([[p["pr"], p["base"], p["head"]] for p in missing]), flush=True)
    cache = audit.Cache(directory / "cache.sqlite")
    assert cache.db.execute("pragma integrity_check").fetchone() == ("ok",)
    assert cache.db.execute("select count(*) from files_v1").fetchone() == (8458,)
    budget, heads = audit.Budget(58), {}
    repo = out / "objects.git"
    repo.mkdir(exist_ok=True)
    audit.git(repo, ["init", "-q", "--bare"])
    audit.git(repo, ["remote", "add", "origin", f"https://github.com/{audit.oma.UPSTREAM}.git"])
    audit.git(repo, ["config", "remote.origin.promisor", "true"])
    audit.git(repo, ["config", "remote.origin.partialclonefilter", "blob:none"])
    # Service the exact 203 the previous job named before taking a fresh all-author window.
    archived = {p["pr"]: {"number": p["pr"], "baseRefOid": p["base"], "headRefOid": p["head"]} for p in missing}
    emit(audit, out, "previous-203", {"complete": False}, check(audit, repo, targets, archived, cache, heads, budget), targets)
    current, info = continuation.inventory(audit, budget)
    pairs = check(audit, repo, targets, current, cache, heads, budget)
    terminal = emit(audit, out, "live-all-authors", info, pairs, targets)
    return 0 if terminal["clear"] else 3


if __name__ == "__main__":
    sys.exit(main())
