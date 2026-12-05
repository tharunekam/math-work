"""Audit the five-file W116 handoff and the second-distance child against current upstream."""
import hashlib
import importlib.util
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
    module = Path("publisher/tools/oma_publish.py")
    spec = importlib.util.spec_from_file_location("fleet_publisher", module)
    publisher = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(publisher)
    batch_state = {}
    paths = publisher.competing_batch_paths(batch_state)
    overlaps = {number: sorted(targets.intersection(entry["paths"]))
                for number, entry in batch_state["competing_batch_files"].items()
                if targets.intersection(entry["paths"])}
    second = {number: sorted(set(SECOND_PATHS).intersection(entry["paths"]))
              for number, entry in batch_state["competing_batch_files"].items()
              if set(SECOND_PATHS).intersection(entry["paths"])}
    assert set(overlaps) or targets.isdisjoint(paths)
    qs = {"view": "earliest", "paths": ",".join(sorted(targets))}
    pending = api("https://lefttosolve.com/api/pending?" + urllib.parse.urlencode({**qs, "by": "tharunekam"}))
    signed = api("https://lefttosolve.com/api/queue?" + urllib.parse.urlencode(qs))
    assert isinstance(pending.get("earliest"), dict)
    assert signed.get("live") and isinstance(signed.get("earliest"), dict)
    existing = json.loads(subprocess.check_output(["gh", "api", "--method", "GET", f"repos/{UP}/pulls",
        "-f", "state=all", "-f", "head=tharunekam:" + manifest["fork_branch"]]))
    result = {"fork": head, "base": base, "main": canonical, "verified_files": len(files),
              "prerequisites": len(manifest["prerequisite_blobs"]), "changed_prerequisites": changed,
              "occupied_main_paths": occupied, "all_author_open_batches": len(batch_state["competing_batch_files"]),
              "all_author_path_collisions": overlaps, "second_distance_batch_collisions": second,
              "pr_on_exact_head": [pr["html_url"] for pr in existing],
              "signed_earliest": signed["earliest"], "pending_earliest": pending["earliest"]}
    result["clear_to_file"] = not any([changed, occupied, overlaps, existing, signed["earliest"], pending["earliest"]])
    EVIDENCE.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
