"""Refresh the live ownership and submission indices for the selected W844 components."""
import concurrent.futures
import contextlib
import datetime
import json
import os
from pathlib import Path
import re
import tempfile
import urllib.error
import urllib.parse
import urllib.request

folder = Path(__file__).resolve().parent
helpers = {}
source = (folder / "audit.py").read_text().split("\ntasks={", 1)[0]
exec(compile(source, "audit.py", "exec"), helpers)
def read_git_utf8(repo, *args):
    return helpers["cmd"]("git", "-C", repo, *args, encoding="utf-8").strip()

helpers["git"] = read_git_utf8
root = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1"
middle_partitions = os.environ.get("W844_PRIORITY_SCOPE") == "middle-partitions"
problem_roots = [root + ".H3", root + ".H4"]
children = (1, 2, 4)
if middle_partitions:
    problem_roots = [parent + ".R1.H3" for parent in problem_roots]
    children = (1, 2, 3, 4)
ids = [name for parent in problem_roots
       for name in [parent, *(parent + ".R1.H" + str(n) for n in children)]]
paths = [path for parent in problem_roots
         for path in ["reductions/" + parent + ".R1.lean",
                      *("proofs/" + parent + ".R1.H" + str(n) + ".lean" for n in children)]]
registered_middle_parents = {
    "reductions/" + root + ".H3.R1.lean": "188f65983b96db3613317e80dfa6f26ff10e2e20",
    "reductions/" + root + ".H4.R1.lean": "58259404c898148cc8ff9c4b7ca1b8c72705f553",
} if middle_partitions else {}
same_problem_proofs = ["proofs/" + name + ".lean" for name in problem_roots]
prerequisite = "reductions/" + root + ".lean"
first_three = [prerequisite, "proofs/" + root + ".H1.lean", "proofs/" + root + ".H2.lean"]
# Monitor the already enrolled prerequisite files along with the new checked intervals.
enrolled_proofs = ["proofs/" + root + f".H{k}.R1.H{j}.lean"
                   for k in (3, 4) for j in (1, 2, 4)] if middle_partitions else []
forward_target = "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.lean"
observed_paths = sorted(set(paths + same_problem_proofs + first_three + list(registered_middle_parents)
                            + enrolled_proofs + [forward_target]))
helpers["IDS"] = ids
helpers["names"] = {name.lower(): name for name in ids}
helpers["pattern"] = re.compile(
    r"(?<![A-Za-z0-9_])(?:" + "|".join(map(re.escape, sorted(ids, key=len, reverse=True))) +
    r")(?:(?=\.R[0-9]+\.lean\b)|(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b)))", re.I)
for name in ids:
    for sample in ("proofs/" + name + ".lean", "reductions/" + name + ".R1.lean"):
        assert any(match.group().lower() == name.lower() for match in helpers["pattern"].finditer(sample))
data = helpers["result"]

def site(endpoint, **params):
    url = "https://www.lefttosolve.com" + endpoint
    if params:
        url += "?" + urllib.parse.urlencode(params)
    request = urllib.request.Request(url, headers={
        "User-Agent": "math-work-proof-priority-audit/1.0", "Accept": "application/json"})
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.load(response)

def board():
    views = {}
    for endpoint in ("queue", "pending"):
        for excluded_author in ("tharunekam", "lefttosolve2"):
            views[endpoint + "_excluding_" + excluded_author] = site(
                "/api/" + endpoint, view="earliest", paths=",".join(observed_paths),
                by=excluded_author)
    cards = {}
    for name in ids:
        try:
            card = site("/api/problems/" + name)
        except urllib.error.HTTPError as error:
            if error.code != 404:
                raise
            card = {"id": name, "unregistered": True}
        try:
            desk = site("/api/desk/board", problem=name)
        except urllib.error.HTTPError as error:
            if error.code not in (400, 404):
                raise
            desk = {"unregistered": True, "team": [], "notes": []}
        cards[name] = {"card": card, "desk": desk}
    data["live"] = {"observed": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                    "views": views, "cards": cards,
                    "w404_batch": site("/api/submissions/719d13cd1d0c0900c95e3528"),
                    "w844_signed_chain": site("/api/receipts", after=46948, limit=4)}
    if middle_partitions:
        helpers["write_receipt"]("middle-partitions-live", {"targets": paths, "observed_paths": observed_paths, **data["live"]})

def canonical():
    refs = helpers["capture"]("canonical", "lefttosolve2/open-math-agents",
                               ["+refs/heads/main:refs/heads/primary"])
    head = refs[0][1]
    old_parent = "reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.lean"
    entries = {path: helpers["git"]("canonical", "ls-tree", "-r", head, "--", path)
               for path in sorted(set(observed_paths + [old_parent]))}
    catalog = json.loads(helpers["git"]("canonical", "show", head + ":data/catalog.json"))
    data["canonical"] = {
        "head": head, "entries": entries, "catalog_meta": catalog.get("meta"),
        "original_prerequisite": {"path": old_parent, "expected_blob": "ef16c23edab3e656240a53630b59f6b570b7de88"},
        "first_three_prerequisite": {"path": prerequisite, "expected_blob": "1f55277f63deb7338ca87b396d3861d9edc8fc45"},
        "first_three_expected_blobs": dict(zip(first_three, ["1f55277f63deb7338ca87b396d3861d9edc8fc45", "2c4de6b2cb83b77c64fec70c00aa6b6fcd5816a2", "bca9ef57e60fd7911f68e57ba0b506f2b015fbaa"])),
    }

def actions():
    tasks = {
        "live": board, "workers": helpers["workers"], "canonical": canonical,
        "all_author_text": helpers["search"],
        "fork": lambda: helpers["scan_fork"]("tharunekam"),
        "original_endpoint_author": lambda: helpers["scan_fork"]("VestigeClub"),
        "original_sieve_author": lambda: helpers["scan_fork"]("tushargupta-hy"),
    }
    errors = {}
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        active = {pool.submit(action): name for name, action in tasks.items()}
        for future in concurrent.futures.as_completed(active):
            name = active[future]
            try:
                future.result()
            except Exception as error:
                errors[name] = str(error)
    return errors

@contextlib.contextmanager
def temporary_checkout_directory():
    previous = Path.cwd()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as temporary:
        try:
            os.chdir(temporary)
            yield
        finally:
            os.chdir(previous)

with temporary_checkout_directory():
    errors = actions()
    own_ref = "refs/heads/workers/w844"
    worker = data.get("workers", {})
    foreign_paths = {name: [row for row in rows if row[0] != own_ref]
                     for name, rows in worker.get("path_hits", {}).items()}
    foreign_mentions = {name: [row for row in rows
                               if any(origin[0] != own_ref for origin in row["origins"])]
                        for name, rows in worker.get("content_hits", {}).items()}
    watched = set(paths + same_problem_proofs)
    queue_hits = {label: {path: value for path, value in response.get("earliest", {}).items()
                          if path in watched}
                  for label, response in data.get("live", {}).get("views", {}).items()}
    report = {
        "at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "paths": paths, "same_problem_proofs": same_problem_proofs,
        "first_three_prerequisite": prerequisite, "first_three_paths": first_three,
        "known_owner_branch": "research/math-fleet/w844",
        "registered_middle_parent_blobs": registered_middle_parents,
        "errors": errors, "foreign_worker_paths": foreign_paths,
        "foreign_worker_mentions": foreign_mentions, "queue_hits": queue_hits,
        "all_author_batch_projection": {
            "shared_worker_source": "7a1ae3a7b79a3edd8055dae439c2b4862d42403a",
            "scope": "Full immutable W245 path archive and shared raw updated-version maps are projected separately.",
        },
        **data,
    }
    helpers["write_receipt"]("middle-partitions" if middle_partitions else "eight-components", report)
    print(json.dumps({"errors": errors, "foreign_worker_paths": foreign_paths,
                      "foreign_worker_mentions": foreign_mentions, "queue_hits": queue_hits}), flush=True)
    if errors:
        raise SystemExit(1)
