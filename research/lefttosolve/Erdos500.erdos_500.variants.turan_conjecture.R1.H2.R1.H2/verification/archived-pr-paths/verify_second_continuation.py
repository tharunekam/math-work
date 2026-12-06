"""Validate W251's frozen source and continuation rows without extracting Git objects."""
import argparse, collections, gzip, hashlib, json, re, shutil, sqlite3, subprocess, tempfile, zipfile
from pathlib import Path

SOURCE_DIGEST = "092652ac1ecad754f386f27499cee7c6e1720b39a32c54b9e9ab2d749bd28898"
SOURCE_RUN = "47583802151"
SOURCE_HEAD = "250a124a1ca9dc727cea2aebf8f4bc1328c39f30"
RUN = "47604898435"
HEAD = "8de18c03d51f85a2cfa458f9e67b18ee1c29d863"
RESULT_ID = 15982595636
RESULT_SIZE = 348934121
RESULT_DIGEST = "ffe3ba39884538ac1072650f5cabcadb97a37b3fe88f25a6aa9abe5102cdc90d"
TERMINAL_HASHES = {
    "current-paths.jsonl.gz": "ae5c0416fd8147091a9513fbb7e949b9fb673c6421287c4fcf01e6d0847e86f6",
    "current-roster.jsonl.gz": "131c76f7411f604fe9e8098da41fb7ac3bcdf0df387a185d4177294a910d8fac",
    "unresolved.jsonl.gz": "e89861dc9580944cb553b552f0ffaba93278fbe091a48668c4db36ced7580115",
}
INPUTS = ("current-roster.jsonl.gz", "current-paths.jsonl.gz", "unresolved.jsonl.gz")
OID = re.compile(r"[0-9a-f]{40}\Z")

def check(ok, message):
    if not ok:
        raise ValueError(message)

def oid(s):
    check(isinstance(s, str) and OID.fullmatch(s), "malformed Git object ID")
    return s

def key(row, roster=False):
    number = row["number" if roster else "pr"]
    check(type(number) is int and number > 0, "malformed PR number")
    return (number, oid(row["baseRefOid" if roster else "base"]),
            oid(row["headRefOid" if roster else "head"]))

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def stream_jsonl(z, name):
    with z.open(name) as entry:
        if name.endswith(".gz"):
            with gzip.GzipFile(fileobj=entry) as g:
                yield from (json.loads(line) for line in g)
        else:
            yield from (json.loads(line) for line in entry)

def member_hash(z, name):
    with z.open(name) as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def census(z, run, head):
    counts = collections.Counter(n.filename for n in z.infolist() if not n.is_dir())
    check(not any(k != 1 for k in counts.values()), "duplicate archive member")
    summary = json.loads(z.read("summary.json"))
    check((summary["run"], summary["head"]) == (run, head), "wrong run/head in archive")
    check(summary["listed"] == 45457 and summary["all_base_branches"] is True,
          "wrong frozen membership count or scope")
    for name in INPUTS:
        check(member_hash(z, name) == summary["sha256"][name], "row-file SHA256 mismatch: " + name)
    roster = {}
    for row in stream_jsonl(z, INPUTS[0]):
        k = key(row, True)
        check(k[0] not in roster, "duplicate roster number")
        roster[k[0]] = (k, row)
    paths, unresolved = {}, set()
    for row in stream_jsonl(z, INPUTS[1]):
        k = key(row)
        check(roster.get(k[0], [None])[0] == k and k not in paths, "path identity mismatch")
        p = row["paths"]
        check(isinstance(p, list) and all(isinstance(a, str) and a and chr(0) not in a for a in p)
              and len(set(p)) == len(p), "invalid changed path vector")
        paths[k] = frozenset(p)
    for row in stream_jsonl(z, INPUTS[2]):
        k = key(row)
        check(roster.get(k[0], [None])[0] == k and k not in unresolved and k not in paths,
              "unresolved identity mismatch")
        unresolved.add(k)
    check(summary["listed"] == len(roster) == len(paths) + len(unresolved)
          and summary["verified"] == len(paths) and summary["unresolved"] == len(unresolved),
          "row cardinalities or partition inconsistent")
    return summary, roster, paths, unresolved

def main():
    p = argparse.ArgumentParser()
    p.add_argument("source_zip", type=Path)
    p.add_argument("result_zip", type=Path)
    p.add_argument("result_artifact_metadata", type=Path)
    p.add_argument("--download-source", action="store_true",
                   help="Fetch the frozen source to the named fresh path, using the existing read-only gh login.")
    p.add_argument("--output", type=Path, help="Also write the compact replay report to a fresh path.")
    args = p.parse_args()
    if args.download_source:
        origin_route = "repos/tharunekam/math-work/actions/artifacts/15968810616"
        origin = json.loads(subprocess.run(["gh", "api", origin_route], check=True,
                                           capture_output=True, timeout=60).stdout)
        check(origin["id"] == 15968810616 and origin["expired"] is False and
              origin["digest"] == "sha256:" + SOURCE_DIGEST and origin["size_in_bytes"] == 204232518
              and origin["workflow_run"]["head_sha"] == SOURCE_HEAD and
              origin["workflow_run"]["id"] == int(SOURCE_RUN), "wrong source artifact API binding")
        with args.source_zip.open("xb") as out:
            subprocess.run(["gh", "api", origin_route + "/zip"], check=True, stdout=out,
                           stderr=subprocess.PIPE, timeout=180)
    metadata = json.loads(args.result_artifact_metadata.read_bytes())
    check(metadata["name"] == f"w251-native-paths-{RUN}-1" and metadata["expired"] is False,
          "wrong or expired result artifact")
    artifact_id = metadata["id"]
    check(type(artifact_id) is int and artifact_id == RESULT_ID and metadata["url"] ==
          f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{artifact_id}",
          "wrong result artifact repository or ID")
    check(metadata["workflow_run"]["id"] == int(RUN) and metadata["workflow_run"]["head_sha"] == HEAD
          and metadata["workflow_run"]["head_branch"] == "research/math-fleet/w251",
          "result artifact is bound to a different run, branch or head")
    check(args.source_zip.stat().st_size == 204232518 and digest(args.source_zip) == SOURCE_DIGEST,
          "source archive bytes disagree with frozen seed")
    result_digest = digest(args.result_zip)
    check(result_digest == RESULT_DIGEST and metadata["digest"] == "sha256:" + result_digest and
          metadata["size_in_bytes"] == args.result_zip.stat().st_size == RESULT_SIZE,
          "result ZIP digest or size mismatch")
    with zipfile.ZipFile(args.source_zip) as old, zipfile.ZipFile(args.result_zip) as new:
        previous, r0, p0, u0 = census(old, SOURCE_RUN, SOURCE_HEAD)
        summary, r1, p1, u1 = census(new, RUN, HEAD)
        check(summary["sha256"] == TERMINAL_HASHES and
              (summary["verified"], summary["unresolved"]) == (15805, 29652),
              "result row files differ from the independently obtained terminal job log")
        check(r0 == r1 and previous["cursor"] == summary["cursor"] and
              previous["membership_scan_finished"] == summary["membership_scan_finished"] and
              previous["upstream"] == summary["upstream"] == "lefttosolve2/open-math-agents",
              "frozen roster, metadata or upstream changed")
        binding = json.loads(new.read("auditor-bindings.json"))
        check(binding["revision"] == "2e2b268cd66510936e654b2d7e81a4f3a8140c61" and
              binding["files"]["tools/oma_publish.py"]["git_blob"] == "9af5ea5447c6e3c3bed880c7656fbfb2f06a9144" and
              binding["files"]["research/math-fleet/workers/w68/open-batch-index/audit.py"]["git_blob"] == "829158c3752505aff5120728dc1cf8564b4a4d7a",
              "inconsistent frozen auditor bindings")
        progress = json.loads(new.read("native-progress.json"))
        check(progress["newly_verified"] == 3783 and progress["next_pr"] == 101895 and
              progress["canonical"] == "4eb23f5f1308f2c5b9e5c04a711343a2976f98fb" and
              progress["source_run"] == SOURCE_RUN and
              progress["source_summary_sha256"] == member_hash(old, "summary.json"), "source summary mismatch")
        certs = {}
        for row in stream_jsonl(new, "new-native-certificates.jsonl"):
            k = key(row)
            check(k in p1 and k not in certs and row["method"] == "git-authenticated-merkle" and
                  row["path_count"] == len(p1[k]), "native-certificate identity or path count mismatch")
            oid(row["merge_base"]); oid(row["merge_base_tree"]); oid(row["head_tree"])
            check(oid(row["canonical_closure"]) == progress["canonical"], "native-certificate closure mismatch")
            certs[k] = row
        check(len(certs) == progress["newly_verified"], "new native rows differ from progress counter")
        # Previously accepted nonempty rows must survive exactly. A native
        # empty observation from an earlier controller must also survive.
        retained_empty = set()
        with tempfile.TemporaryDirectory() as directory:
            cache_path = Path(directory) / "source.sqlite"
            with old.open("cache.sqlite") as origin, cache_path.open("xb") as target:
                shutil.copyfileobj(origin, target)
            db = sqlite3.connect(cache_path.resolve().as_uri() + "?immutable=1", uri=True)
            try:
                for pr, base, head in db.execute("""
                    SELECT f.pr, f.base, f.head FROM files_v1 f JOIN receipts_v1 r
                    ON f.pr=r.pr AND f.base=r.base AND f.head=r.head WHERE f.paths='[]'
                    AND r.method='git-authenticated-merkle' AND length(r.merge_base)=40"""):
                    k = (pr, base, head)
                    if k in p0 and not p0[k]:
                        retained_empty.add(k)
            finally:
                db.close()
        retained = {k for k, paths in p0.items() if paths} | retained_empty
        check(all(p1.get(k) == p0[k] for k in retained), "previously verified paths changed")
        check(not (retained & certs.keys()) and set(p1) == retained | certs.keys(),
              "result contains missing, duplicate or uncertified new paths")
        result = {
            "run": int(RUN), "attempt": 1, "job": 145941178790, "head": HEAD,
            "artifact": metadata["id"], "artifact_size": args.result_zip.stat().st_size,
            "artifact_sha256": result_digest, "source_artifact": 15968810616,
            "source_artifact_sha256": SOURCE_DIGEST, "frozen_listed": len(r1),
            "previous_paths": len(p0), "previous_unresolved": len(u0),
            "retained_paths": len(retained), "previous_unauthenticated_empty": len(p0)-len(retained),
            "new_native_certificates": len(certs), "new_native_empty_rows": sum(not p1[k] for k in certs),
            "new_empty_with_identical_root_trees": sum(not p1[k] and certs[k]["merge_base_tree"] == certs[k]["head_tree"] for k in certs),
            "empty_different_root_trees_for_separate_native_replay": [k[0] for k in certs if not p1[k] and certs[k]["merge_base_tree"] != certs[k]["head_tree"]],
            "verified": len(p1), "unresolved": len(u1),
            "native_status": summary["status"], "native_pause": summary["counters"].get("pause"),
            "native_next_pr": progress["next_pr"], "row_file_sha256": summary["sha256"],
            "scope": "Exact source and output bytes, frozen roster and retained row vectors, and all new certificate-to-row bindings. No claim of current live membership."
        }
        output = json.dumps(result, indent=2, ensure_ascii=True, sort_keys=True) + "\n"
        if args.output is not None:
            with args.output.open("x", encoding="utf-8", newline="\n") as out:
                out.write(output)
        print(output, end="")
if __name__ == "__main__":
    main()
