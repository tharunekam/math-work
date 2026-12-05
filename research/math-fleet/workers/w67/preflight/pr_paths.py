"""Inventory the exact proof path on upstream PR heads. Uses only GraphQL queries."""

import json
import os
import re
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib import error, request

REPO = "lefttosolve2/open-math-agents"
TARGET = "proofs/Erdos114.erdos_114.lean"
ARTIFACT = Path("pr-path-coverage")
PAGE = """
query($state: [PullRequestState!]!, $order: IssueOrderField!, $after: String,
      $size: Int!, $path: String!) {
  rateLimit { cost remaining resetAt }
  repository(owner: "lefttosolve2", name: "open-math-agents") {
    pullRequests(states: $state, first: $size, after: $after,
                 orderBy: {field: $order, direction: DESC}) {
      totalCount pageInfo { endCursor hasNextPage }
      nodes { number state mergedAt updatedAt headRefOid
              headRef { target { ... on Commit { oid file(path: $path) { oid } } } } }
    }
  }
}
"""


def utc():
    return datetime.now(timezone.utc).replace(microsecond=0)


def iso(dt):
    return dt.isoformat().replace("+00:00", "Z")


class Transient(Exception):
    pass


class Audit:
    def __init__(self):
        self.started = utc()
        self.deadline = time.monotonic() + 85 * 60
        self.checked = {}
        self.remaining = None
        self.summary = {
            "repository": REPO, "path": TARGET, "started": iso(self.started),
            "merge_cutoff": iso(self.started - timedelta(days=7)),
            "worker_sha": os.getenv("GITHUB_SHA"), "run_id": os.getenv("GITHUB_RUN_ID"),
            "method": "Exact path at recorded immutable PR head, including inherited files.",
            "phases": {}, "requests": 0, "rate_limit": None, "coverage_complete": False,
        }

    def query(self, document, variables):
        if time.monotonic() >= self.deadline:
            raise RuntimeError("85-minute query budget exhausted")
        if self.remaining is not None and self.remaining < 15:
            raise RuntimeError("GitHub GraphQL primary budget below 15 points")
        body = json.dumps({"query": document, "variables": variables}).encode()
        req = request.Request("https://api.github.com/graphql", data=body, headers={
            "Authorization": "Bearer " + os.environ["GH_TOKEN"],
            "User-Agent": "math-work-w67-path-preflight", "Content-Type": "application/json",
        })
        self.summary["requests"] += 1
        try:
            with request.urlopen(req, timeout=40) as response:
                reply = json.load(response)
        except error.HTTPError as exc:
            if exc.code in (502, 503, 504):
                raise Transient(f"HTTP {exc.code}") from exc
            raise RuntimeError(f"GitHub HTTP {exc.code}; retry-after={exc.headers.get('Retry-After')}") from exc
        except (OSError, ValueError) as exc:
            raise Transient(type(exc).__name__) from exc
        if reply.get("errors"):
            details = "; ".join(e["message"] for e in reply["errors"])[:500]
            if any(word in details.lower() for word in ("timeout", "timed out", "resource limit")):
                raise Transient(details)
            raise RuntimeError(details)
        data = reply["data"]
        self.summary["rate_limit"] = data["rateLimit"]
        self.remaining = data["rateLimit"]["remaining"]
        return data["repository"]

    def lookup(self, oids):
        # A missing source ref (e.g. after merge) is not an absent proof. Resolve
        # the exact commit independently in the upstream fork network.
        out = {}
        for start in range(0, len(oids), 25):
            group = oids[start:start + 25]
            if not all(re.fullmatch(r"[0-9a-f]{40}", oid) for oid in group):
                raise ValueError("Invalid PR head object ID")
            fields = " ".join(
                f'h{i}: object(oid: "{oid}") {{ ... on Commit {{ oid file(path: $path) {{ oid }} }} }}'
                for i, oid in enumerate(group)
            )
            doc = ('query($path:String!){rateLimit{cost remaining resetAt} '
                   'repository(owner:"lefttosolve2",name:"open-math-agents"){' + fields + "}}")
            found = self.query(doc, {"path": TARGET})
            for i, oid in enumerate(group):
                obj = found[f"h{i}"]
                out[oid] = obj if obj and obj.get("oid") == oid else None
        return out

    def scan(self, label, state, order, cutoff, journal):
        stat = {"pages": 0, "observations": 0, "fully_paginated": False}
        self.summary["phases"][label] = stat
        cursor, size = None, 100
        enumerated = set()
        while True:
            try:
                repo = self.query(PAGE, {"state": [state], "order": order, "after": cursor,
                                         "size": size, "path": TARGET})
            except Transient:
                if size <= 25:
                    raise
                size //= 2
                time.sleep(4)
                continue
            prs = repo["pullRequests"]
            stat.setdefault("first_total", prs["totalCount"])
            stat.update(last_total=prs["totalCount"], pages=stat["pages"] + 1)
            rows, missing, boundary = [], set(), False
            for pr in prs["nodes"]:
                enumerated.add(pr["number"])
                if cutoff and pr["updatedAt"] < cutoff:
                    boundary = True
                    break
                if state == "MERGED" and pr["mergedAt"] < self.summary["merge_cutoff"]:
                    continue
                oid = pr["headRefOid"]
                obj = (pr["headRef"] or {}).get("target")
                if not obj or obj.get("oid") != oid:
                    obj = None
                    missing.add(oid)
                rows.append((pr, obj))
            recovered = self.lookup(sorted(missing))
            for pr, obj in rows:
                oid = pr["headRefOid"]
                exact = obj or recovered.get(oid)
                result = "unresolved_head" if exact is None else "absent"
                entry = exact["file"] if exact is not None else None
                if entry is not None:
                    result = "path_present"
                row = {"phase": label, "pr": pr["number"], "state": pr["state"], "head": oid,
                       "updated_at": pr["updatedAt"], "merged_at": pr["mergedAt"],
                       "result": result, "blob": entry["oid"] if entry else None}
                self.checked[(pr["number"], oid)] = row
                journal.write(json.dumps(row, separators=(",", ":")) + "\n")
                stat["observations"] += 1
            journal.flush()
            info = prs["pageInfo"]
            if boundary or not info["hasNextPage"]:
                stat["distinct_enumerated"] = len(enumerated)
                if not boundary and len(enumerated) < min(stat["first_total"], stat["last_total"]):
                    raise RuntimeError(f"{label} connection ended below reported total")
                stat.update(fully_paginated=True, stopped_at_cutoff=boundary)
                return
            if not info["endCursor"] or info["endCursor"] == cursor:
                raise RuntimeError("GitHub returned a nonadvancing cursor")
            cursor = info["endCursor"]
            if stat["pages"] % 50 == 0:
                print(f'{label}: {stat["pages"]} pages, {stat["observations"]} PR observations', flush=True)

    def run(self):
        ARTIFACT.mkdir(exist_ok=True)
        try:
            with (ARTIFACT / "heads.jsonl").open("w") as journal:
                self.scan("open", "OPEN", "CREATED_AT", None, journal)
                self.scan("merged_7d", "MERGED", "UPDATED_AT", self.summary["merge_cutoff"], journal)
                # Include arrivals, reopenings and updated heads observed during the first scans.
                self.scan("open_refresh", "OPEN", "UPDATED_AT", iso(self.started), journal)
                self.scan("merged_refresh", "MERGED", "UPDATED_AT", iso(self.started), journal)
            self.summary["coverage_complete"] = all(
                row["result"] != "unresolved_head" for row in self.checked.values()
            )
        except Exception as exc:
            self.summary["error"] = f"{type(exc).__name__}: {exc}"
        self.summary.update(finished=iso(utc()), unique_heads=len(self.checked),
                            unresolved=[r for r in self.checked.values() if r["result"] == "unresolved_head"],
                            matches=[r for r in self.checked.values() if r["result"] == "path_present"])
        summary = json.dumps(self.summary, indent=2) + "\n"
        (ARTIFACT / "summary.json").write_text(summary)
        print(json.dumps({k: v for k, v in self.summary.items() if k not in ("matches", "unresolved")}))
        print(f'{len(self.summary["matches"])} matching PR heads, {len(self.summary["unresolved"])} unresolved')
        return 0 if self.summary["coverage_complete"] and not self.summary["matches"] else 1


if __name__ == "__main__":
    sys.exit(Audit().run())
