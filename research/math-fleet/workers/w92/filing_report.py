"""Recount one archived W92 filing census and attach the separately recorded site observation."""
import hashlib
import io
import json
import os
from collections import Counter
from pathlib import Path
import re
import sys
from urllib.request import Request, urlopen
from zipfile import ZipFile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w92"
TERMS = ("erdos470", "erdős470", "erdos 470", "erdős 470", "weird number", "weird prime")
FILED = {192808, 192803, 190309, 187015, 175597, 135742, 183348, 183288,
         182318, 181558, 181221, 180722, 170337, 27725}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def get(path):
    request = Request("https://api.github.com/repos/" + REPO + "/" + path,
                      headers={"Accept": "application/vnd.github+json", "User-Agent": "W92-filing-receipt"})
    request.add_unredirected_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    with urlopen(request, timeout=90) as response:
        return response.read()

def emit(key, payload):
    print(key + " " + json.dumps(payload, separators=(",", ":")), flush=True)

def main(config):
    aid = config["audit_artifact_id"]
    meta = json.loads(get(f"actions/artifacts/{aid}"))
    original = meta["workflow_run"]
    assert config["repository"] == REPO
    assert original["id"] == config["audit_run_id"] and original["head_branch"] == BRANCH
    assert original["head_sha"] == config["audit_source_commit"]
    assert meta["name"] == config["audit_artifact_name"]
    archive = get(f"actions/artifacts/{aid}/zip")
    assert len(archive) == config["audit_zip_bytes"] == meta["size_in_bytes"]
    assert sha(archive) == config["audit_zip_sha256"] == meta["digest"].removeprefix("sha256:")
    with ZipFile(io.BytesIO(archive)) as z:
        members = [i.filename for i in z.infolist() if not i.is_dir()]
        assert len(members) == len(set(members))
        assert set(members) == {"summary.json", "prs.jsonl", "fork-refs.json",
                                "fork-path-results.json", "shortlist-path-results.json"}
        raw_hashes = {p: {"sha256": sha(z.read(p)), "bytes": len(z.read(p))} for p in members}
        summary = json.loads(z.read("summary.json"))
        assert not summary["complete"] and summary["target"] == config["target"]
        assert "official_queue" not in summary
        final_refs = json.loads(z.read("fork-refs.json"))
        fork_paths = json.loads(z.read("fork-path-results.json"))
        short_paths = json.loads(z.read("shortlist-path-results.json"))
        source_scans = summary["scans"]
        expected_labels = {"tharunekam/OPEN", "lefttosolve2/OPEN", "lefttosolve2/MERGED",
                           "lefttosolve2/OPEN/delta", "lefttosolve2/MERGED/delta", "fork_branches"}
        assert set(source_scans) == expected_labels and all(v["complete"] for v in source_scans.values())
        assert all(type(v) is bool for table in (fork_paths, short_paths) for v in table.values())
        assert len({b for b, _ in final_refs}) == len(final_refs) == source_scans["fork_branches"]["count"]
        assert {h for _, h in final_refs} == set(fork_paths)
        assert len(fork_paths) == source_scans["fork_branches"]["distinct_commits"]
        counts, short_counts = Counter(), Counter()
        all_prs, all_heads, shortlisted_prs, shortlisted = set(), set(), set(), []
        seen = {k: set() for k in expected_labels if k != "fork_branches"}
        for line in z.read("prs.jsonl").splitlines():
            label, number, head, title, candidate = json.loads(line)
            owner, state = label.split("/")[:2]
            assert label in seen and isinstance(number, int) and re.fullmatch("[0-9a-f]{40}", head)
            match = any(t in title.lower() for t in TERMS) or (owner == "lefttosolve2" and number in FILED)
            assert type(candidate) is bool and candidate == match
            counts[label] += 1
            seen[label].add(number)
            all_prs.add((owner, number))
            all_heads.add((owner, number, head))
            if candidate:
                short_counts[label] += 1
                shortlisted.append((owner, number, state, head))
                shortlisted_prs.add((owner, number))
        scans = {}
        for label, numbers in seen.items():
            entry = source_scans[label]
            assert counts[label] == entry["count"]
            scans[label] = dict(rows=counts[label], distinct_prs=len(numbers), shortlist_rows=short_counts[label],
                                pages=entry["pages"], last_connection_total=entry["connection_total"])
        assert Counter(shortlisted) == Counter(tuple(r) for r in summary["shortlist"])
        assert {row[3] for row in shortlisted} == set(short_paths)
        assert len(short_paths) == summary["shortlist_head_count"]
        branch_hits = [{"branch": name, "head": head} for name, head in final_refs if fork_paths[head]]
        short_hits = [list(row) for row in shortlisted if short_paths[row[3]]]
        reported_hits = summary["exact_matches"]
        assert all(row["path"] == config["target"] for row in reported_hits)
        assert all(any(r["number"] == h["branch"] and r["head"] == h["head"] for r in reported_hits)
                   for h in branch_hits)
        assert all(any(r["owner"] == owner and r["number"] == n and r["head"] == oid for r in reported_hits)
                   for owner, n, _, oid in short_hits)
    observation = config["site_observation"]
    assert sha(observation["raw_response"].encode()) == observation["response_sha256"]
    site = json.loads(observation["raw_response"])
    assert site["asOf"] == observation["as_of"] and isinstance(site["earliest"], dict)
    from urllib.parse import parse_qs, urlparse
    route = urlparse(observation["url"])
    assert route.scheme == "https" and route.netloc == "www.lefttosolve.com" and route.path == "/api/pending"
    assert parse_qs(route.query) == {"view":["earliest"], "by":[observation["author_parameter"]],
                                    "paths":[config["target"]]}
    result = {"schema_version": 1, "original_run": config["audit_run_id"],
              "original_job": config["audit_job_id"], "original_commit": original["head_sha"],
              "original_job_conclusion": "failure", "original_github_stages_complete": True,
              "original_summary_complete": summary["complete"], "merged_cutoff": summary["since"],
              "scan_start": summary["start"], "target_path": config["target"],
              "original_artifact_id": aid, "original_zip_sha256": sha(archive),
              "original_zip_bytes": len(archive), "artifact_members": raw_hashes,
              "scans": scans, "pr_inventory_rows": sum(counts.values()), "distinct_prs": len(all_prs),
              "distinct_owner_pr_head_observations": len(all_heads),
              "shortlist_rows": len(shortlisted), "shortlist_distinct_prs": len(shortlisted_prs),
              "shortlist_distinct_head_trees": len(short_paths), "final_fork_branches": len(final_refs),
              "final_fork_distinct_head_trees": len(fork_paths),
              "fork_branch_hits_at_last_scan": branch_hits, "shortlist_hits": short_hits,
              "original_reported_exact_matches": reported_hits,
              "site_observation": observation, "official_exact_path_entry": site["earliest"].get(config["target"]),
              "official_exact_path_present": config["target"] in site["earliest"],
              "reporter_commit": os.environ["GITHUB_SHA"], "reporter_run": os.environ["GITHUB_RUN_ID"],
              "coverage": "The archived inventory covers fork and upstream open PR metadata, upstream mergers since the specified cutoff, and upstream deltas. Exact path checks cover shortlisted immutable PR heads and all fork branch heads at the closing scan. Site evidence is a separately timed, author-parameterized lookup. Other PR head trees were not tested for the path."}
    emit("W92_FILING_REPORT", result)
    # Preserve the original summary text as small records, including its original incomplete status.
    import base64
    with ZipFile(io.BytesIO(archive)) as z:
        data = base64.b64encode(z.read("summary.json")).decode("ascii")
    chunks = [data[i:i+5000] for i in range(0, len(data), 5000)]
    for i, chunk in enumerate(chunks):
        emit("W92_FILING_ORIGINAL", {"index":i, "parts":len(chunks), "data":chunk})

if __name__ == "__main__":
    main(json.loads(Path(sys.argv[1]).read_bytes()))
