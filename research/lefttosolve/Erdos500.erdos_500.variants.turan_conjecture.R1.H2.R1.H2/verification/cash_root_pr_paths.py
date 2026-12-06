"""Screen the prize roots and ordinary-support proof files at immutable upstream PR heads in one bounded walk."""
import argparse
from datetime import datetime, timedelta, timezone
import gzip
import hashlib
import json
from pathlib import Path
import re
import time
import types

SHARED = "6c5581274b616b0f85610ffb1176ed9c9d9ae045"
HEAD = "5340cab5edcc7912b0e2605c426536adf7966d24"
BASE = "2f2c4a5502cbd25aada872017c5c5df2e709dc1a"
BLOB = "f0a656fca1fac385d3a55379097b06f532c0a804"
FILES = {"hodge": "proofs/wp-hodge-conjecture.lean",
         "hodgeOrdinary": "proofs/wp-hodge-conjecture.R2.H2.lean",
         "hodgeSurface": "proofs/wp-hodge-conjecture.R2.H2.R1.H1.lean",
         "hodgeHigher": "proofs/wp-hodge-conjecture.R2.H2.R1.H2.lean",
         "yangMills": "proofs/wpc-yang-mills-existence-and-mass-gap.lean"}
SHA = re.compile(r"[0-9a-f]{40}\Z")


def require(condition, text):
    if not condition:
        raise ValueError(text)


def oid(value):
    return isinstance(value, str) and SHA.fullmatch(value) is not None


def utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


class Budget:
    def __init__(self, seconds):
        self.end = time.monotonic() + seconds

    def check(self, delay=0):
        if time.monotonic() + delay >= self.end:
            raise TimeoutError("finite census time budget exhausted")

    def sleep(self, seconds):
        self.check(seconds)
        time.sleep(seconds)

    time = staticmethod(time.time)


def projected(data, alias):
    if isinstance(data, list):
        return [projected(x, alias) for x in data]
    if isinstance(data, dict):
        return {("candidate" if k == alias else k): projected(v, alias)
                for k, v in data.items() if k not in FILES or k == alias}
    return data


class Reader:
    """Reuse the pinned single-file error verifier and HTTP transport."""
    def __init__(self, source, budget):
        raw = Path(source).read_bytes()
        require(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == SHARED,
                "shared checker identity")
        code = compile(raw, str(source), "exec")

        def instance():
            obj = types.ModuleType("pinned_head_paths")
            exec(code, obj.__dict__)
            obj.time = budget
            return obj
        self.budget = budget
        self.one = instance()
        self.wire = instance()
        self.bound = {}
        for path in set(FILES.values()) | {self.one.PROOF}:
            obj = instance()
            obj.PROOF = path
            self.bound[path] = obj
        self.wire.response_data = self.normalize
        fields = " ".join(a + ":file(path:$" + a + "){oid path mode}" for a in FILES)
        declarations = ",".join("$" + a + ":String!" for a in FILES)

        self.page = self.one.PAGE
        self.batches = {}
        for count in range(1, 21):
            template = self.one.batch_query(count)
            require(template.count("$path:String!") == 1 and template.count(self.one.ENTRY) == count,
                    "unexpected pinned immutable query")
            self.batches[count] = template.replace("$path:String!", declarations).replace(self.one.ENTRY, fields)
        self.fallback = self.batches[1]
        self.positive = self.fallback.replace('owner:"lefttosolve2"', 'owner:"tharunekam"')
        require(self.positive != self.fallback, "fork query binding")

    def normalize(self, payload, document, variables):
        if document == self.page:
            return self.one.response_data(payload, self.one.PAGE, variables)
        paths = dict.fromkeys(FILES, self.one.PROOF) if document == self.positive else FILES
        require(all(variables.get(a) == p for a, p in paths.items()), "unexpected exact path")
        head_vars = {k: v for k, v in variables.items() if k not in FILES}
        count = len(head_vars)
        require(1 <= count <= 20 and set(head_vars) == {f"h{i}" for i in range(count)}
                and all(oid(v) for v in head_vars.values()), "invalid immutable head variables")
        if document == self.positive:
            require(head_vars == {"h0": HEAD}, "unexpected positive fork head")
        else:
            require(document == self.batches[count], "unexpected multi-file query")
        if not isinstance(payload, dict) or not isinstance(payload.get("data"), dict):
            raise RuntimeError("GraphQL returned no data: " + json.dumps(self.one.reported_errors(payload))[:1400])
        data, errors = payload["data"], payload.get("errors", [])
        require(isinstance(errors, list), "invalid GraphQL envelope")
        grouped = {a: [] for a in FILES}
        for err in errors:
            at = err.get("path") if isinstance(err, dict) else None
            require(isinstance(at, list) and at and isinstance(at[-1], str) and at[-1] in grouped,
                    "unattributed GraphQL error: " + repr(err)[:350])
            grouped[at[-1]].append({**err, "path": at[:-1] + ["candidate"]})
        for a, es in grouped.items():
            if es:
                single = self.bound[paths[a]]
                single.response_data({"data": projected(data, a), "errors": es}, single.batch_query(count),
                                     {"path": paths[a], **head_vars})
        return data

    def get(self, doc, **variables):
        self.budget.check()
        if doc == self.page:
            return self.wire.query(doc, variables)
        if "oid" in variables:
            oid_value = variables["oid"]
            paths = dict.fromkeys(FILES, self.one.PROOF) if doc == self.positive else FILES
            data = self.wire.query(doc, {**paths, "h0": oid_value})
            return {"repository": {"object": data["repository"]["h0"]}}
        return self.wire.query(doc, {**variables, **FILES})

    def with_heads(self, nodes):
        """Resolve all requested paths on each roster head, preserving each completed group."""
        for start in range(0, len(nodes), 20):
            group = nodes[start:start + 20]
            heads = list(dict.fromkeys(pr["headRefOid"] for pr in group))
            require(all(oid(h) for h in heads), "invalid roster head")
            variables = {f"h{i}": h for i, h in enumerate(heads)}
            repo = self.get(self.batches[len(heads)], **variables)["repository"]
            values = {h: repo[alias] for alias, h in variables.items()}
            for pr in group:
                tip = values[pr["headRefOid"]]
                yield pr, tip

    def controls(self):
        d = self.one.query(self.one.CONTROL, {"path": self.one.PROOF, "head": HEAD, "base": BASE})
        fork, parent = d["fork"]["object"], d["upstream"]["object"]
        expected = {"oid": BLOB, "path": self.one.PROOF, "mode": 33188}
        require(fork["oid"] == HEAD and fork["candidate"] == expected and
                parent["oid"] == BASE and parent["candidate"] is None, "original control failed")
        good = self.get(self.positive, oid=HEAD)["repository"]["object"]
        bad = self.get(self.fallback, oid=BASE)["repository"]["object"]
        ys = entries(good, HEAD, {a: self.one.PROOF for a in FILES})
        ns = entries(bad, BASE, FILES)
        require(all(v == expected for v in ys.values()) and all(v is None for v in ns.values()),
                "all positive and negative path controls must pass")
        return {"original": {"fork": fork, "parent": parent}, "all_positive_fork": good,
                "cash_paths_absent_at_pinned_parent": bad}


def entries(commit, expected, paths):
    require(oid(expected) and isinstance(commit, dict) and commit.get("oid") == expected,
            "unbound commit")
    result = {}
    for a, path in paths.items():
        e = commit[a]
        if e is not None:
            require(isinstance(e, dict) and e.get("path") == path and oid(e.get("oid"))
                    and type(e.get("mode")) is int and 0 < e["mode"], "malformed positive entry")
        result[a] = e
    return result


def stamp(value):
    require(isinstance(value, str) and
            re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", value) is not None,
            "invalid timestamp")
    return value


def census(r, dest, budget, max_pages=1800):
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    start = utc()
    recent = (datetime.now(timezone.utc) - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    controls, visited, gaps, phases, fatal = {}, {}, {}, {}, None
    pages = 0
    try:
        budget.check()
        controls = r.controls()
        for name, state, order, direction, cutoff in (
                ("open", "OPEN", "CREATED_AT", "ASC", None),
                ("recent_merged", "MERGED", "UPDATED_AT", "DESC", recent),
                ("changed_open", "OPEN", "UPDATED_AT", "DESC", start),
                ("changed_merged", "MERGED", "UPDATED_AT", "DESC", start)):
            cursor, seen_cursors, last_stamp = None, set(), None
            phase = phases[name] = {"state": state, "cutoff": cutoff, "pages": 0,
                                    "observations": 0, "finished": False}
            while True:
                budget.check()
                require(pages < max_pages, "finite page budget exhausted")
                d = r.get(r.page, state=state, order=order, direction=direction,
                          cursor=cursor, limit=100)
                pages += 1
                con = d["repository"]["pullRequests"]
                nodes, page = con["nodes"], con["pageInfo"]
                require(isinstance(nodes, list) and type(page["hasNextPage"]) is bool,
                        "malformed PR connection")
                past = False
                page_rows = []
                for pr, tip in r.with_heads(nodes):
                    updated = stamp(pr["updatedAt"])
                    require(pr["state"] == state, "unexpected PR state")
                    if cutoff:
                        require(last_stamp is None or updated <= last_stamp,
                                "moving cursor changed chronological order; incomplete")
                        last_stamp = updated
                        if updated < cutoff:
                            past = True
                            continue
                    if state == "MERGED" and stamp(pr["mergedAt"]) < recent:
                        continue
                    n, base, head = pr["number"], pr["baseRefOid"], pr["headRefOid"]
                    require(type(n) is int and n > 0 and oid(base) and oid(head)
                            and isinstance(pr["baseRefName"], str), "invalid PR identity")
                    key = (n, base, head)
                    if not isinstance(tip, dict) or tip.get("oid") != head:
                        budget.check()
                        tip = r.get(r.fallback, oid=head)["repository"]["object"]
                        if not isinstance(tip, dict) or tip.get("oid") != head:
                            if key not in visited:
                                gaps[key] = {"number": n, "base": base, "head": head,
                                             "phase": name, "reason": "immutable head unavailable"}
                            continue
                    found = entries(tip, head, FILES)
                    require(key not in visited or visited[key]["entries"] == found,
                            "immutable path entries changed")
                    visited[key] = {"number": n, "base_ref": pr["baseRefName"], "base": base,
                                    "head": head, "state_observed": state, "updated": updated,
                                    "merged": pr["mergedAt"], "entries": found}
                    page_rows.append(visited[key])
                    gaps.pop(key, None)
                    phase["observations"] += 1
                with gzip.open(dest / "observations.partial.jsonl.gz", "at", encoding="utf-8") as journal:
                    for row in page_rows:
                        journal.write(json.dumps(row, separators=(",", ":")) + "\n")
                phase["pages"] += 1
                with (dest / "progress.jsonl").open("a", encoding="utf-8") as journal:
                    journal.write(json.dumps({"phase": name, "page": phase["pages"], "checked": len(visited),
                                              "unresolved": len(gaps), "utc": utc()}) + "\n")
                if pages % 50 == 0:
                    print("CASH_CENSUS_PROGRESS", name, pages, len(visited), len(gaps), flush=True)
                if past or not page["hasNextPage"]:
                    phase["finished"] = True
                    break
                nxt = page["endCursor"]
                require(isinstance(nxt, str) and bool(nxt) and nxt not in seen_cursors,
                        "repeated or missing cursor")
                seen_cursors.add(nxt)
                cursor = nxt
                budget.sleep(0.45)
    except Exception as e:
        fatal = {"type": type(e).__name__, "message": str(e)[:1500]}
    rows = [visited[k] for k in sorted(visited)]
    raw = b"".join((json.dumps(v, separators=(",", ":")) + "\n").encode() for v in rows)
    (dest / "versions.jsonl.gz").write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))
    hits = [{"kind": "exact_proof_path", "path": FILES[a], "entry": e,
             **{k: row[k] for k in ("number", "base_ref", "base", "head", "state_observed")}}
            for row in rows for a, e in row["entries"].items() if e is not None]
    result = {"schema": 2, "shared_scanner_git_blob": SHARED, "targets": FILES,
              "started": start, "finished": utc(), "recent_merged_since": recent,
              "controls": controls, "phases": phases, "partial_error": fatal,
              "scan_complete": bool(controls) and fatal is None and not gaps and len(phases) == 4
                               and all(p["finished"] for p in phases.values()),
              "versions_with_all_paths": len(visited), "rows_sha256": hashlib.sha256(raw).hexdigest(),
              "hits": hits, "unresolved_versions": [gaps[k] for k in sorted(gaps)],
              "scope": "Observed open and recent merged PR head trees across all titles and base branches. "
                       "Only the listed exact proof paths are queried. An entry can be inherited or nonregular; "
                       "verify its mode and changed files before attributing a proof. Reductions and deletions "
                       "are not audited. Pagination and tail sweeps do not create an atomic GitHub snapshot."}
    (dest / "report.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("CASH_ROOT_PR_PATHS_V2 " + json.dumps({k: result[k] for k in (
        "scan_complete", "versions_with_all_paths", "rows_sha256", "partial_error", "phases")}
        | {"hits": len(hits), "unresolved": len(gaps)}), flush=True)
    for hit in hits[:30]:
        print("CASH_ROOT_PATH_HIT_V2 " + json.dumps(hit, separators=(",", ":")), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shared", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    timer = Budget(105 * 60)
    result = census(Reader(args.shared, timer), args.result, timer)
    raise SystemExit(0 if result["scan_complete"] else 2)
