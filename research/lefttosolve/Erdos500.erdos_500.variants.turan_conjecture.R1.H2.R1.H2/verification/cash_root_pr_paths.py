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
import zipfile
from urllib.error import HTTPError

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
        """Resolve all requested paths; bisect an exhausted gateway-failed batch.

        The pinned transport has already applied its bounded retries. A smaller
        immutable query can recover a gateway failure due to query size. Never
        split authorization, rate-limit or validation failures; never interpret
        a failure as an absent path. Singleton failures remain fatal.
        """
        def resolve(group):
            heads = list(dict.fromkeys(pr["headRefOid"] for pr in group))
            require(all(oid(h) for h in heads), "invalid roster head")
            variables = {f"h{i}": h for i, h in enumerate(heads)}
            try:
                repo = self.get(self.batches[len(heads)], **variables)["repository"]
            except HTTPError as error:
                if error.code not in (502, 503, 504) or len(heads) <= 1:
                    raise
                mid = len(group) // 2
                print("CASH_CENSUS_SPLIT", len(heads), error.code, flush=True)
                yield from resolve(group[:mid])
                yield from resolve(group[mid:])
                return
            values = {h: repo[alias] for alias, h in variables.items()}
            for pr in group:
                yield pr, values[pr["headRefOid"]]

        for start in range(0, len(nodes), 20):
            yield from resolve(nodes[start:start + 20])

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


SOURCE = "research/lefttosolve/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2/verification"
LEGACY_FIVE = "0667902e14139ed1881afbdc8cef5ef45a84a8e8"
WORKFLOW = ".github/workflows/w390-cash-root-pr-paths.yml"
CREATED_PHASES = ("open", "open_refresh")


def source_oid(path):
    raw = Path(path).read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest()


def scan_scope():
    return {"repository": "lefttosolve2/open-math-agents", "paths": FILES,
            "shared_scanner": SHARED, "page_size": 100, "base_branches": "all",
            "created_order": "OPEN CREATED_AT ASC", "updates": "UPDATED_AT DESC",
            "merge_window_days": 1}


def verified_row(row):
    number, base, head = (row[k] for k in ("number", "base", "head"))
    require(type(number) is int and number > 0 and oid(base) and oid(head)
            and isinstance(row["base_ref"], str) and row["base_ref"], "invalid archived PR identity")
    require(row["state_observed"] in ("OPEN", "MERGED"), "invalid archived state")
    stamp(row["updated"])
    if row["state_observed"] == "MERGED":
        stamp(row["merged"])
    else:
        require(row["merged"] is None, "open row has merge time")
    require(set(row["entries"]) == set(FILES), "incomplete archived path vector")
    entries({"oid": head, **row["entries"]}, head, FILES)
    return number, base, head


def check_open_pages(pages, retained):
    stages = list(pages)
    require(set(stages) <= set(CREATED_PHASES), "unknown archived cursor phase")
    if pages.get("open_refresh"):
        require(pages.get("open") and pages["open"][-1]["next"] is None,
                "refresh cursor precedes completed open pass")
    for history in pages.values():
        require(isinstance(history, list), "invalid cursor history")
        previous, seen = None, set()
        for index, page in enumerate(history, 1):
            size = page["roster_size"]
            require(type(size) is int and type(page["observations"]) is int
                    and 0 <= page["observations"] <= size <= 100, "invalid archived page count")
            for boundary in (page["first_version"], page["last_version"]):
                require((boundary is None) if size == 0 else
                        isinstance(boundary, list) and len(boundary) == 3
                        and tuple(boundary) in retained, "unbound archived page boundary")
            require(page["page"] == index and page["after"] == previous
                    and (index == 1 or previous is not None), "broken page cursor chain")
            following = page["next"]
            require(following is None or isinstance(following, str) and following
                    and following not in seen, "invalid or repeated archived cursor")
            seen.add(following)
            previous = following


def load_archive(archive, meta, run, artifact_id, sha256):
    require(type(artifact_id) is int and artifact_id > 0 and meta["id"] == artifact_id
            and re.fullmatch("[0-9a-f]{64}", sha256) and meta["digest"] == "sha256:" + sha256
            and meta["size_in_bytes"] == archive.stat().st_size <= 128 << 20, "archive metadata differs")
    require(meta.get("expired") is False and run["id"] == meta["workflow_run"]["id"]
            and run["head_sha"] == meta["workflow_run"]["head_sha"] and oid(run["head_sha"])
            and run["head_branch"] == "research/math-fleet/w390"
            and run["repository"]["full_name"] == run["head_repository"]["full_name"] == "tharunekam/math-work"
            and run["path"] == WORKFLOW and type(run["run_attempt"]) is int and run["run_attempt"] >= 1
            and meta["name"] == f"w390-cash-root-pr-paths-{run['head_sha']}-{run['run_attempt']}",
            "archive producer run differs")
    with archive.open("rb") as stream:
        checksum = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            checksum.update(chunk)
        require(checksum.hexdigest() == sha256, "bad ZIP digest")
    with zipfile.ZipFile(archive) as bundle:
        names = bundle.namelist()
        require(len(names) == len(set(names)), "duplicate ZIP member")
        require(all(bundle.getinfo(n).file_size <= 32 << 20 for n in names if n.endswith((".json", ".txt"))),
                "manifest member too large")
        report = json.loads(bundle.read("report.json"))
        require(report["targets"] == FILES and report["shared_scanner_git_blob"] == SHARED,
                "archive path scope differs")
        old_scope = report["schema"] == 2
        # Explicitly bind the already authenticated schema-3 archive to its
        # immutable producer. Changing retry behavior changes our own blob,
        # not the semantics of the archived vectors or their scope.
        known_predecessor = (
            artifact_id == 16160908052
            and run["id"] == 47873103044
            and run["head_sha"] == "a87174783c5f337b22709482256c90d169929845"
            and sha256 == "b0866a2bfdff0902693610e2e738606dc5095741fe53a95ec9e8db7df6fe75a3"
            and report["schema"] == 3
        )
        chronological_predecessor = (
            artifact_id == 16501773932
            and run["id"] == 48750283785
            and run["head_sha"] == "e76f5752f0d8dc04241b231b49c70e7d82080931"
            and sha256 == "775d4818b5dbfe124932248c5ea980c13348817efc2efae999858eb872d36c94"
            and report["schema"] == 3
        )
        producer = (LEGACY_FIVE if old_scope else
                    "d236805ba220dee752b382c820a944370ec75eef" if known_predecessor else
                    "bde1a4dc3f0b9b63abe2f1492c179ae07eca0697" if chronological_predecessor
                    else source_oid(__file__))
        sources = {}
        for line in bundle.read("source-blobs.txt").decode().splitlines():
            blob, path = line.split(" ", 1)
            require(path not in sources and oid(blob), "duplicate or malformed source binding")
            sources[path] = blob
        require(sources.get(SOURCE + "/cash_root_pr_paths.py") == producer
                and sources.get(SOURCE + "/pr_head_paths.py") == SHARED, "archive scanner identity differs")
        positive = {"oid": BLOB, "mode": 33188, "path": "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.lean"}
        controls = report["controls"]
        require(controls["original"] == {"fork": {"oid": HEAD, "candidate": positive},
                                         "parent": {"oid": BASE, "candidate": None}}
                and controls["all_positive_fork"] == {"oid": HEAD, **dict.fromkeys(FILES, positive)}
                and controls["cash_paths_absent_at_pinned_parent"] == {"oid": BASE, **dict.fromkeys(FILES)},
                "archive controls differ")
        rows, by_head, digest, size = {}, {}, hashlib.sha256(), 0
        with bundle.open("versions.jsonl.gz") as stream, gzip.GzipFile(fileobj=stream) as decoded:
            for line in decoded:
                size += len(line)
                require(size <= 128 << 20, "archived rows exceed the input bound")
                digest.update(line)
                row = json.loads(line)
                key = verified_row(row)
                require(key not in rows and by_head.setdefault(key[2], row["entries"]) == row["entries"],
                        "duplicate version or conflicting immutable head")
                rows[key] = row
        require(len(rows) == report["versions_with_all_paths"] and digest.hexdigest() == report["rows_sha256"],
                "archive rows differ from report")
        checkpoint = None
        if not old_scope:
            require(report["schema"] == 3, "unknown archive schema")
            page_bytes = bundle.read("open-checkpoint.json")
            checkpoint = json.loads(page_bytes)
            require(hashlib.sha256(page_bytes).hexdigest() == report["checkpoint_sha256"]
                    and checkpoint["scope"] == scan_scope()
                    and stamp(checkpoint["started"]) == report["started"]
                    and stamp(checkpoint["recent_merged_since"]) == report["recent_merged_since"],
                    "archive checkpoint binding differs")
            gap_keys = {(g["number"], g["base"], g["head"]) for g in report["unresolved_versions"]}
            check_open_pages(checkpoint["pages"], set(rows) | gap_keys)
            for name, history in checkpoint["pages"].items():
                observed = report["phases"].get(name, {})
                require(observed.get("pages", 0) == len(history) and
                        bool(observed.get("finished")) == bool(history and history[-1]["next"] is None),
                        "archive page progress differs")
        # A legacy artifact has no cursor. A completed artifact starts a fresh observation.
        # In either case only the authenticated immutable file vectors transfer.
        gaps = {}
        if report["scan_complete"]:
            checkpoint = None
        if checkpoint:
            for gap in report["unresolved_versions"]:
                metadata = gap["metadata"]
                key = verified_row({**metadata, "entries": dict.fromkeys(FILES)})
                require(key == (gap["number"], gap["base"], gap["head"]) and key not in rows
                        and key not in gaps, "unbound archived gap")
                gaps[key] = gap
        return {"artifact": artifact_id, "digest": sha256, "by_head": by_head,
                "rows": rows if checkpoint else {}, "gaps": gaps, "checkpoint": checkpoint}


def cached_heads(r, nodes, known):
    # Freeze cache membership for this page. Duplicate heads still consume the correct
    # number of live roster rows when newly resolved entries are inserted into known.
    marked = [(pr, known.get(pr["headRefOid"])) for pr in nodes]
    pending = iter(r.with_heads([pr for pr, cached in marked if cached is None]))
    for pr, cached in marked:
        if cached is None:
            observed, tip = next(pending)
            require(observed == pr, "immutable batch changed the roster ordering")
            yield pr, tip
        else:
            yield pr, {"oid": pr["headRefOid"], **cached}


def save_checkpoint(dest, checkpoint):
    raw = (json.dumps(checkpoint, sort_keys=True) + "\n").encode()
    temporary = dest / "open-checkpoint.tmp"
    temporary.write_bytes(raw)
    temporary.replace(dest / "open-checkpoint.json")
    return hashlib.sha256(raw).hexdigest()


def census(r, dest, budget, max_pages=1800, seed=None):
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    start = utc()
    recent = (datetime.now(timezone.utc) - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    this_start = start
    anchor = seed["checkpoint"] if seed else None
    visited = dict(seed["rows"]) if seed else {}
    known = dict(seed["by_head"]) if seed else {}
    controls, phases, fatal = {}, {}, None
    gaps = dict(seed["gaps"]) if seed else {}
    observed_keys = set()
    latest_metadata = {}
    full_open_walk_this_pass = False
    checkpoint = anchor or {"scope": scan_scope(), "started": start,
                            "recent_merged_since": recent, "pages": {}}
    start, recent = checkpoint["started"], checkpoint["recent_merged_since"]
    refresh = bool(anchor and anchor["pages"].get("open"))
    planned = [("open", "OPEN", "CREATED_AT", "ASC", None)]
    if refresh:
        planned.append(("open_refresh", "OPEN", "CREATED_AT", "ASC", None))
    planned.extend([("recent_merged", "MERGED", "UPDATED_AT", "DESC", recent),
                    ("changed_open", "OPEN", "UPDATED_AT", "DESC", start),
                    ("changed_merged", "MERGED", "UPDATED_AT", "DESC", start)])
    if refresh:
        planned.append(("final_open", "OPEN", "UPDATED_AT", "DESC", this_start))
    pages = 0
    try:
        budget.check()
        controls = r.controls()
        for name, state, order, direction, cutoff in planned:
            cursor, seen_cursors, last_stamp = None, set(), None
            phase = phases[name] = {"state": state, "cutoff": cutoff, "pages": 0,
                                    "observations": 0, "finished": False}
            history = checkpoint["pages"].setdefault(name, []) if name in CREATED_PHASES else []
            if history:
                cursor = history[-1]["next"]
                phase.update(pages=len(history), observations=sum(x["observations"] for x in history),
                             finished=cursor is None)
                seen_cursors = {x["next"] for x in history}
                if cursor is None:
                    continue
            from_first_page = cursor is None
            if name == "open_refresh" and from_first_page:
                # The new full roster supersedes observations from the historical suffix.
                latest_metadata.clear()
            while True:
                # Validate chronological ordering before spending any immutable-head
                # requests. Retry the same cursor, never advance past an inverted
                # page, and never infer absence from an inconsistent roster.
                for attempt in range(3):
                    budget.check()
                    require(pages < max_pages, "finite page budget exhausted")
                    d = r.get(r.page, state=state, order=order, direction=direction,
                              cursor=cursor, limit=100)
                    pages += 1
                    con = d["repository"]["pullRequests"]
                    nodes, page = con["nodes"], con["pageInfo"]
                    require(isinstance(nodes, list) and len(nodes) <= 100 and type(page["hasNextPage"]) is bool,
                            "malformed PR connection")
                    inversion = None
                    if cutoff:
                        previous = last_stamp
                        for pr in nodes:
                            updated = stamp(pr["updatedAt"])
                            require(pr["state"] == state, "unexpected PR state")
                            if previous is not None and updated > previous:
                                inversion = (pr["number"], previous, updated)
                                break
                            previous = updated
                    if inversion is None:
                        break
                    print("CASH_CENSUS_ORDER_RETRY", name, attempt + 1, *inversion, flush=True)
                    require(attempt < 2, "moving cursor changed chronological order; incomplete")
                    budget.sleep(1 + attempt)
                past = False
                page_rows = []
                for pr, tip in cached_heads(r, nodes, known):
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
                    latest_metadata[n] = (state, key)
                    if not isinstance(tip, dict) or tip.get("oid") != head:
                        budget.check()
                        tip = r.get(r.fallback, oid=head)["repository"]["object"]
                        if not isinstance(tip, dict) or tip.get("oid") != head:
                            if key not in visited:
                                metadata = {"number": n, "base_ref": pr["baseRefName"], "base": base,
                                            "head": head, "state_observed": state, "updated": updated,
                                            "merged": pr["mergedAt"]}
                                gaps[key] = {"number": n, "base": base, "head": head, "metadata": metadata,
                                             "phase": name, "reason": "immutable head unavailable"}
                            continue
                    found = entries(tip, head, FILES)
                    require(known.setdefault(head, found) == found, "immutable head changed between versions")
                    observed_keys.add(key)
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
                following = None if past or not page["hasNextPage"] else page["endCursor"]
                if not past and page["hasNextPage"]:
                    require(isinstance(following, str) and following and following not in seen_cursors,
                            "repeated or missing cursor")
                phase["pages"] += 1
                if name in CREATED_PHASES:
                    bounds = [[pr["number"], pr["baseRefOid"], pr["headRefOid"]] for pr in nodes]
                    history.append({"page": phase["pages"], "after": cursor, "next": following,
                                    "roster_size": len(nodes), "observations": len(page_rows),
                                    "first_version": bounds[0] if bounds else None,
                                    "last_version": bounds[-1] if bounds else None})
                    save_checkpoint(dest, checkpoint)
                with (dest / "progress.jsonl").open("a", encoding="utf-8") as journal:
                    journal.write(json.dumps({"phase": name, "page": phase["pages"], "checked": len(visited),
                                              "unresolved": len(gaps), "utc": utc()}) + "\n")
                if pages % 50 == 0:
                    print("CASH_CENSUS_PROGRESS", name, pages, len(visited), len(gaps), flush=True)
                if following is None:
                    phase["finished"] = True
                    if name in CREATED_PHASES and from_first_page:
                        full_open_walk_this_pass = True
                    break
                seen_cursors.add(following)
                cursor = following
                budget.sleep(0.45)
        # A PR can leave the live roster while its historic immutable head is unresolved.
        # Keep that gap through retries, and close it only after an exact five-path response.
        old_gaps = [key for key in (seed["gaps"] if seed else {}) if key in gaps]
        for key in old_gaps:
            head = key[2]
            if head not in known:
                tip = r.get(r.fallback, oid=head)["repository"]["object"]
                if not isinstance(tip, dict) or tip.get("oid") != head:
                    continue
                known[head] = entries(tip, head, FILES)
            visited[key] = {**gaps.pop(key)["metadata"], "entries": known[head]}
    except Exception as e:
        fatal = {"type": type(e).__name__, "message": str(e)[:1500]}
    rows = [visited[k] for k in sorted(visited)]
    raw = b"".join((json.dumps(v, separators=(",", ":")) + "\n").encode() for v in rows)
    (dest / "versions.jsonl.gz").write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))
    hits = [{"kind": "exact_proof_path", "path": FILES[a], "entry": e,
             **{k: row[k] for k in ("number", "base_ref", "base", "head", "state_observed")}}
            for row in rows for a, e in row["entries"].items() if e is not None]
    latest_open = {key for state, key in latest_metadata.values() if state == "OPEN"}
    open_rows = [{"number": n, "base": b, "head": h, "resolved": (n, b, h) in visited}
                 for n, b, h in sorted(latest_open)]
    open_raw = b"".join((json.dumps(row, separators=(",", ":")) + "\n").encode() for row in open_rows)
    (dest / "open-observed-this-pass.jsonl.gz").write_bytes(gzip.compress(open_raw, compresslevel=6, mtime=0))
    finished = bool(controls) and fatal is None and not gaps and len(phases) == len(planned) and all(
        phase["finished"] for phase in phases.values())
    result = {"schema": 3, "shared_scanner_git_blob": SHARED, "targets": FILES,
              "checkpoint_sha256": save_checkpoint(dest, checkpoint),
              "resumed_artifact": seed["artifact"] if seed else None,
              "resumed_digest": seed["digest"] if seed else None,
              "restored_versions": len(seed["rows"]) if seed else 0,
              "versions_observed_this_pass": len(observed_keys),
              "hits_observed_this_pass": [h for h in hits if (h["number"], h["base"], h["head"]) in observed_keys],
              "pass_started": this_start,
              "versions_not_observed_this_pass": len(visited.keys() - observed_keys),
              "open_metadata_this_pass": {
                  "member": "open-observed-this-pass.jsonl.gz", "uncompressed_sha256": hashlib.sha256(open_raw).hexdigest(),
                  "distinct_prs": len(latest_open), "resolved_prs": len(latest_open & visited.keys()),
                  "complete_created_order_walk_from_first_page": full_open_walk_this_pass,
                  "complete_fresh_walk_and_updates": finished and full_open_walk_this_pass,
                  "hits": [h for h in hits if (h["number"], h["base"], h["head"]) in latest_open],
                  "scope": "Latest OPEN metadata from this invocation. Starting the fresh complete-roster replay discards earlier suffix observations; subsequently observed MERGED PRs drop out. This is a moving roster."},
              "historical_only_hits": [h for h in hits if (h["number"], h["base"], h["head"]) not in observed_keys],
              "started": start, "finished": utc(), "recent_merged_since": recent,
              "controls": controls, "phases": phases, "partial_error": fatal,
              "scan_complete": finished,
              "versions_with_all_paths": len(visited), "rows_sha256": hashlib.sha256(raw).hexdigest(),
              "hits": hits, "unresolved_versions": [gaps[k] for k in sorted(gaps)],
              "scope": "Observed open and recent merged PR head trees across all titles and base branches. "
                       "Only the listed exact proof paths are queried. An entry can be inherited or nonregular; "
                       "verify its mode and changed files before attributing a proof. Reductions and deletions "
                       "are not audited. Pagination and tail sweeps do not create an atomic GitHub snapshot."}
    (dest / "report.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("CASH_ROOT_PR_PATHS_V2 " + json.dumps({k: result[k] for k in (
        "scan_complete", "versions_with_all_paths", "rows_sha256", "partial_error", "phases")}
        | {"hits": len(hits), "unresolved": len(gaps),
           "open_prs_observed_this_pass": len(latest_open),
           "open_hits_observed_this_pass": len(result["open_metadata_this_pass"]["hits"]),
           "complete_fresh_walk_and_updates": result["open_metadata_this_pass"]["complete_fresh_walk_and_updates"]}), flush=True)
    for hit in hits[:30]:
        print("CASH_ROOT_PATH_HIT_V2 " + json.dumps(hit, separators=(",", ":")), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shared", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("--resume", type=Path, nargs=3, metavar=("ZIP", "METADATA", "RUN"))
    parser.add_argument("--artifact-id", type=int)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if bool(args.resume) != bool(args.artifact_id) or bool(args.resume) != bool(args.sha256):
        parser.error("resume requires the ZIP, artifact metadata, run metadata, ID and SHA-256 together")
    seed = None
    if args.resume:
        archive, metadata, run = args.resume
        seed = load_archive(archive, json.loads(metadata.read_bytes()), json.loads(run.read_bytes()),
                            args.artifact_id, args.sha256)
    timer = Budget(105 * 60)
    result = census(Reader(args.shared, timer), args.result, timer, seed=seed)
    raise SystemExit(0 if result["scan_complete"] else 2)
