"""Audit the five-file W116 handoff and the second-distance child against current upstream."""
import hashlib
import os
import tempfile
import time
import re
import json
import subprocess
import urllib.parse
import urllib.request
from pathlib import Path

UP = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
WORK = Path("worker")
PACKET = WORK / "research/math-fleet/workers/w116/delivery/READY_FOR_PUBLISH.json"
EVIDENCE = Path("audit.json")
SECOND = "erdos-132.R2.H1.R1.H1"
SECOND_PATHS = ["proofs/" + SECOND + ".lean", "reductions/" + SECOND + ".R1.lean"]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def api(url):
    request = urllib.request.Request(url, headers={"User-Agent": "OMA-fleet-read-audit"})
    with urllib.request.urlopen(request, timeout=40) as response:
        assert response.status == 200
        return json.load(response)


def rest_json(endpoint):
    for attempt in range(5):
        result = subprocess.run(["gh", "api", endpoint], capture_output=True)
        if result.returncode == 0:
            try:
                return json.loads(result.stdout)
            except ValueError:
                pass
        if attempt == 4:
            raise RuntimeError(f"Cannot read {endpoint}: {result.stderr.decode()[:350]}")
        time.sleep(2 ** attempt)


def contributor_paths(repo, pr, wanted):
    head = pr["head"]
    fork = (head.get("repo") or {}).get("full_name", "")
    oid = head["sha"]
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", fork) or not re.fullmatch("[0-9a-f]{40}", oid):
        return None
    proc = subprocess.run(["git", "-C", str(repo), "fetch", "--quiet", "--no-tags", "--depth=1",
                           "--filter=blob:none", "--no-write-fetch-head",
                           "https://github.com/" + fork + ".git", oid], capture_output=True, timeout=120)
    if proc.returncode:
        return None
    return git(repo, "ls-tree", "-r", "--name-only", oid, "--", *sorted(wanted)).decode().splitlines()


def missing_ref_paths(repo, n, wanted):
    endpoint = f"repos/{UP}/pulls/{n}"
    before = rest_json(endpoint)
    if before["state"] == "closed":
        return []
    # This one-file head no longer has an advertised refs/pull ref. Its complete
    # GitHub files response is archived beside this preflight, pinned to the SHA.
    prior = json.loads(Path(__file__).with_name("w116-reviewed-heads.json").read_text())
    known = prior.get(str(n))
    if known and known["head"] == before["head"]["sha"] and len(known["files"]) == before["changed_files"]:
        files = known["files"]
    else:
        actual = contributor_paths(repo, before, wanted)
        if actual is not None:
            confirm = rest_json(endpoint)
            assert confirm["head"]["sha"] == before["head"]["sha"]
            return actual
        count = before["changed_files"]
        assert count < 3000
        files = []
        for page in range(1, (count + 99) // 100 + 1):
            rows = rest_json(f"{endpoint}/files?per_page=100&page={page}")
            files.extend(row["filename"] for row in rows)
        assert len(files) == count
    after = rest_json(endpoint)
    assert after["head"]["sha"] == before["head"]["sha"]
    return sorted(wanted.intersection(files))


def open_batch_additions(canonical_repo, canonical, wanted):
    """A proposed new file must exist in a PR's head tree. Reading trees avoids executing PR code."""
    base_missing = set(wanted) - set(git(canonical_repo, "ls-tree", "-r", "--name-only",
                                        canonical, "--", *sorted(wanted)).decode().splitlines())
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        helper = scratch / "batch_lib.sh"
        helper.write_bytes(git(canonical_repo, "show", canonical + ":tools/batch_lib.sh"))
        queue = scratch / "queue.tsv"
        subprocess.run(["bash", "-uo", "pipefail", "-c",
                        'source "$1" && REPO=$2 && list_open_batches "$3"',
                        "w116-audit", str(helper), UP, str(queue)], check=True,
                       env=dict(os.environ, BATCH_LIST_SECONDS="1200"))
        numbers = [int(row.split()[0]) for row in queue.read_text().splitlines()]
        assert numbers and len(set(numbers)) == len(numbers)
        matches = {}
        unresolved = {}
        missing_heads = []
        for start in range(0, len(numbers), 96):
            group = numbers[start:start + 96]
            advertised = git(canonical_repo, "ls-remote", "origin",
                             *[f"refs/pull/{n}/head" for n in group]).decode().splitlines()
            live = {int(row.split()[1].split("/")[2]): row.split()[0] for row in advertised}
            if live:
                git(canonical_repo, "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
                    "--no-write-fetch-head", "origin", *sorted(set(live.values())))
            for n in group:
                if n in live:
                    paths = git(canonical_repo, "ls-tree", "-r", "--name-only",
                                live[n], "--", *sorted(base_missing)).decode().splitlines()
                else:
                    missing_heads.append(n)
                    try:
                        paths = missing_ref_paths(canonical_repo, n, base_missing)
                    except (RuntimeError, subprocess.SubprocessError, ValueError, AssertionError) as exc:
                        unresolved[str(n)] = str(exc)[:400]
                        print(f"Unresolved PR {n}: {exc}", flush=True)
                        continue
                if paths:
                    matches[str(n)] = paths
            EVIDENCE.write_text(json.dumps({"scan_complete": False, "examined": min(start + 96, len(numbers)),
                "total": len(numbers), "all_author_path_collisions": matches, "unresolved": unresolved}) + "\n")
            if start % 960 == 0:
                print(f"Examined {min(start + 96, len(numbers))}/{len(numbers)} batch trees", flush=True)
        return len(numbers), matches, missing_heads, unresolved


def main():
    manifest = json.loads(PACKET.read_text())
    files = manifest["files"]
    targets = set(manifest["exclusion_paths"])
    fork = Path("fork")
    upstream = Path("canonical")
    head = git(fork, "rev-parse", "HEAD").decode().strip()
    base = manifest["upstream_base"]
    canonical = git(upstream, "rev-parse", "HEAD").decode().strip()
    assert head == manifest["fork_head"]
    assert git(fork, "rev-parse", "HEAD^").decode().strip() == base
    assert git(fork, "diff", "--name-status", base, head).decode().splitlines() == sorted("A\t" + p for p in files)
    for path, entry in files.items():
        assert hashlib.sha256(git(fork, "show", head + ":" + path)).hexdigest() == entry["sha256"]
    assert len(files) == 5
    changed = [p for p, sha in manifest["prerequisite_blobs"].items()
               if git(upstream, "rev-parse", canonical + ":" + p).decode().strip() != sha]
    occupied = git(upstream, "ls-tree", "-r", "--name-only", canonical, "--", *sorted(targets)).decode().splitlines()
    count, held, missing_heads, unresolved = open_batch_additions(upstream, canonical, targets | set(SECOND_PATHS))
    overlaps = {n: sorted(targets.intersection(paths)) for n, paths in held.items()
                if targets.intersection(paths)}
    second = {n: sorted(set(SECOND_PATHS).intersection(paths)) for n, paths in held.items()
              if set(SECOND_PATHS).intersection(paths)}
    qs = {"view": "earliest", "paths": ",".join(sorted(targets))}
    pending = api("https://lefttosolve.com/api/pending?" + urllib.parse.urlencode({**qs, "by": "tharunekam"}))
    signed = api("https://lefttosolve.com/api/queue?" + urllib.parse.urlencode(qs))
    assert isinstance(pending.get("earliest"), dict)
    assert signed.get("live") and isinstance(signed.get("earliest"), dict)
    existing = json.loads(subprocess.check_output(["gh", "api", "--method", "GET", f"repos/{UP}/pulls",
        "-f", "state=all", "-f", "head=tharunekam:" + manifest["fork_branch"]]))
    result = {"scan_complete": True, "unresolved": unresolved, "fork": head, "base": base, "main": canonical, "verified_files": len(files),
              "prerequisites": len(manifest["prerequisite_blobs"]), "changed_prerequisites": changed,
              "occupied_main_paths": occupied, "all_author_open_batches": count,
              "unadvertised_heads_resolved_via_rest": missing_heads, "all_author_path_collisions": overlaps, "second_distance_batch_collisions": second,
              "pr_on_exact_head": [pr["html_url"] for pr in existing],
              "signed_earliest": signed["earliest"], "pending_earliest": pending["earliest"]}
    result["clear_to_file"] = not any([unresolved, changed, occupied, overlaps, existing, signed["earliest"], pending["earliest"]])
    EVIDENCE.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
