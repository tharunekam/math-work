"""Verify every updated PR head since the frozen 51,754-PR census, plus all current fork tips."""
from datetime import datetime, timezone
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from zipfile import ZipFile
import gzip
import json
import re
import subprocess
import sys


def import_scan(source):
    spec = spec_from_file_location("ordinal_objects", source)
    scan = module_from_spec(spec)
    spec.loader.exec_module(scan)
    definitions = json.loads((source.parent / "finite-current-targets.json").read_bytes())
    exact = {p.split("/",1)[1].encode() for row in definitions.values() for p in row["exact"]}
    prefixes = {d["alternatives"].encode()+b".R" for d in definitions.values() if d["alternatives"]}
    ordinal = scan.TARGET.encode()+b"."
    alternatives = rb"[1-9][0-9]*(?:\.[RH][1-9][0-9]*)*(?:\.disproof)?\.lean"
    pieces = [re.escape(name) for name in exact | {ordinal+b"lean", ordinal+b"disproof.lean"}]
    pieces.extend(re.escape(prefix)+alternatives for prefix in prefixes | {ordinal+b"R"})
    rule = re.compile(b"(?:"+b"|".join(pieces)+b")")
    fast = re.compile(b" "+rule.pattern+b"\x00")
    def directories(ids, repo):
        result = {}
        url = "https://github.com/"+scan.REPO+".git"
        subprocess.run(scan.GIT+["fetch", "-q", "--depth=1", "--no-tags", "--no-write-fetch-head",
                       "--no-auto-maintenance", "--recurse-submodules=no", "--filter=tree:0","--stdin",url],
                       cwd=repo,env=scan.ENV,input=("\n".join(ids)+"\n").encode(),
                       stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=300)
        with subprocess.Popen(scan.GIT+["cat-file","--batch"],cwd=repo,env=scan.ENV,
                              stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
            for oid in ids:
                proc.stdin.write((oid+"\n").encode()); proc.stdin.flush()
                header=proc.stdout.readline().split()
                if header==[oid.encode(),b"missing"]:
                    continue
                assert len(header)==3 and header[:2]==[oid.encode(),b"tree"]
                data=proc.stdout.read(int(header[2]))
                assert len(data)==int(header[2]) and proc.stdout.read(1)==b"\n"
                from hashlib import sha1
                assert sha1(b"tree "+header[2]+b"\x00"+data).hexdigest()==oid
                result[oid]=[[name.decode(),mode.decode(),blob] for mode,name,blob in scan.entries(data)
                             if rule.fullmatch(name)] if fast.search(data) else []
            proc.stdin.close()
        return result
    read = scan.read_group
    def normalized(kind, ids, repo):
        if kind == "directories":
            return directories(ids,repo)
        records = read(kind, ids, repo)
        if kind == "roots":
            for folders in records.values():
                for item in folders.values():
                    if item[0] == "040000":
                        item[0] = "40000"
        return records
    scan.read_group = normalized
    return scan


def updated(scan, cutoff):
    result = {}
    sources = {}
    for state in ("OPEN", "MERGED"):
        after = None
        pages = 0
        while True:
            page = scan.query(dict(cursor=after, state=state, order="UPDATED_AT"))
            pages += 1
            for row in page["nodes"]:
                if row["updatedAt"] < cutoff:
                    continue
                if state == "MERGED" and (row["mergedAt"] or "") < cutoff:
                    continue
                assert scan.OID.fullmatch(row["headRefOid"])
                result[row["number"]] = dict(row, state=state)
            if not page["pageInfo"]["hasNextPage"] or any(r["updatedAt"] < cutoff for r in page["nodes"]):
                break
            next_cursor = page["pageInfo"]["endCursor"]
            if not next_cursor or next_cursor == after:
                raise ValueError("incomplete updated PR cursor")
            after = next_cursor
        sources[state] = pages
    return result, sources


def physical(scan, repo, named):
    scan.REPO = repo
    heads = set(named.values())
    commits, missing = scan.scan("commits", heads, 240)
    assert not missing and set(commits) == heads
    roots, missing = scan.scan("roots", commits.values(), 240)
    assert not missing
    assert all(mode == "40000" for tree in roots.values() for mode, _ in tree.values())
    dirs, missing = scan.scan("directories", [oid for tree in roots.values() for _, oid in tree.values()], 128)
    assert not missing
    matches = []
    for name, head in named.items():
        root = commits[head]
        for folder, (_, oid) in roots[root].items():
            for filename, mode, blob in dirs[oid]:
                matches.append(dict(name=name, head=head, path=folder + "/" + filename, mode=mode, blob=blob))
    return {"source": repo, "named_refs": len(named), "distinct_heads": len(commits),
            "root_count": len(roots), "directories": len(dirs), "matches": matches,
            "all_objects_verified": True}


if __name__ == "__main__":
    scan = import_scan(Path(sys.argv[1]))
    roster = Path("roster.zip")
    assert sha256(roster.read_bytes()).hexdigest() == "3250c8535f3c53dae9807b2633709a63c574a487a2ee3ce75705cd634cb4adf0"
    with ZipFile(roster) as archive:
        raw = gzip.decompress(archive.read("roster.jsonl.gz"))
    assert sha256(raw).hexdigest() == "0ae8e9f75eda3e10dec667ff837048cfaf8481909165e2dd4fa43686668ac318"
    frozen = {r["headRefOid"] for r in map(json.loads, raw.splitlines())}
    anchor = scan.now()
    current, pages = updated(scan, "2026-12-05T20:43:06Z")
    named = {str(n): r["headRefOid"] for n, r in current.items() if r["headRefOid"] not in frozen}
    upstream = "lefttosolve2/open-math-agents"
    origin = "tharunekam/open-math-agents"
    initial = physical(scan, upstream, named)
    fork = subprocess.check_output(["git", "ls-remote", "--heads", "https://github.com/" + origin + ".git"], text=True)
    forks = {name.removeprefix("refs/heads/"): oid for oid, name in (line.split() for line in fork.splitlines())}
    fork_scan = physical(scan, origin, forks)
    scan.REPO = upstream
    latest, more_pages = updated(scan, anchor)
    inherited = frozen | set(named.values())
    rest = {str(n): r["headRefOid"] for n, r in latest.items() if r["headRefOid"] not in inherited}
    latest_scan = physical(scan, upstream, rest)
    result = {"target": scan.TARGET, "since": "2026-12-05T20:43:06Z", "first_end": anchor,
              "observed_updated": len(current), "passes": pages, "new_heads": initial,
              "all_live_fork_heads": fork_scan, "fork_refs": forks, "delta_passes": more_pages,
              "second_updated": len(latest), "final_new_heads": latest_scan,
              "full_updated_pr_rows": current, "final_updated_pr_rows": latest, "finished": scan.now()}
    scan.save("latest-pr-and-fork.json", result)
    print("ALL_CURRENT_PATH_HITS",json.dumps({k:len(result[k]["matches"]) for k in ("new_heads","all_live_fork_heads","final_new_heads")}),flush=True)
    for field in ("new_heads","all_live_fork_heads","final_new_heads"):
        summary = result[field]
        summary["ordinal_path_hits"] = [m for m in summary["matches"] if m["path"].split("/",1)[1].startswith(scan.TARGET+".")]
        summary["candidate_path_hits"] = len(summary.pop("matches"))
    print("FRESH_PR_AND_FORK", json.dumps({k: result[k] for k in ("since","first_end","observed_updated",
          "new_heads","all_live_fork_heads","second_updated","final_new_heads","finished")}), flush=True)
