"""Read-only PR coverage for prize targets. Run: GH_TOKEN=... python pr_paths_fallback.py.

Keep the pr-path-coverage artifact (especially coverage.sqlite) between retries.
Git objects are temporary. No refs, files, or credentials are sent to a repository.
"""
import argparse
import datetime as dt
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile
import time
from urllib import error, parse, request

REPO = "lefttosolve2/open-math-agents"
REMOTE = f"https://github.com/{REPO}.git"
IDS = ["Erdos32.erdos_32", "Erdos78.erdos_78", "Erdos89.erdos_89",
       "Erdos713.erdos_713.parts.i", "Erdos713.erdos_713.parts.ii", "Erdos1029.erdos_1029"]
NAMES = {f"{name}.lean".encode() for name in IDS}
HEX = re.compile(r"[0-9a-f]{40}")
NULL = "0" * 40


def iso(now):
    return dt.datetime.fromtimestamp(now, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def epoch(stamp):
    return int(dt.datetime.fromisoformat(stamp.replace("Z", "+00:00")).timestamp())


def git(args, *, cwd=None, data=None, timeout=200):
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")
    cp = subprocess.run(["git", "-c", "http.version=HTTP/1.1", *args], cwd=cwd, input=data,
                        capture_output=True, timeout=timeout, env=env)
    if cp.returncode:
        raise RuntimeError(f"git {args[0]} exited {cp.returncode}: {cp.stderr.decode(errors='replace')[-1200:]}")
    return cp.stdout


class SplitWindow(Exception):
    """A bounded search repeatedly timed out or returned incomplete results."""


class Auditor:
    def __init__(self, out, seconds, batch):
        self.out = out
        self.out.mkdir(parents=True, exist_ok=True)
        self.end = time.monotonic() + seconds
        self.batch = batch
        self.last_request = 0.0
        self.db = sqlite3.connect(out / "coverage.sqlite")
        self.db.executescript("""
            CREATE TABLE IF NOT EXISTS config (k TEXT PRIMARY KEY, v TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS windows (
              phase TEXT PRIMARY KEY, predicate TEXT, stop INTEGER, cursor INTEGER,
              complete INTEGER DEFAULT 0, pages INTEGER DEFAULT 0, span INTEGER DEFAULT 14400);
            CREATE TABLE IF NOT EXISTS coverage_windows (
              phase TEXT, lo INTEGER, hi INTEGER, total INTEGER, observed TEXT,
              PRIMARY KEY(phase,lo));
            CREATE TABLE IF NOT EXISTS members (
              phase TEXT, number INTEGER, created INTEGER, PRIMARY KEY(phase,number));
            CREATE TABLE IF NOT EXISTS heads (number INTEGER PRIMARY KEY, sha TEXT);
            CREATE TABLE IF NOT EXISTS checked (sha TEXT PRIMARY KEY, root TEXT, proofs TEXT);
            CREATE TABLE IF NOT EXISTS trees (oid TEXT PRIMARY KEY, hits TEXT);
        """)
        with self.db:
            self.config("repo", REPO)
            self.config("names", json.dumps(sorted(n.decode() for n in NAMES)))
            previous = self.db.execute("SELECT v FROM config WHERE k='schema'").fetchone()
            if previous == ("pr-search-tree-v2",):
                # An ordered prefix of a capped search response cannot certify the earlier cursor.
                # Archive the prior inventory and keep immutable head/tree inspections as reusable evidence.
                for table in ("config", "windows", "members", "heads"):
                    self.db.execute(f"CREATE TABLE v2_{table} AS SELECT * FROM {table}")
                for table in ("windows", "members", "heads", "coverage_windows"):
                    self.db.execute(f"DELETE FROM {table}")
                self.db.execute("DELETE FROM config WHERE k IN ('schema','start','refresh_stop','tip_observed')")
            self.config("schema", "pr-search-tree-v3")
            self.start = int(self.config("start", str(int(time.time())), fixed=False))
            self.window("open", "is:open", self.start)
            self.window("merged", f"is:merged merged:{iso(self.start-7*86400)}..{iso(self.start)}", self.start)

    def config(self, k, value, fixed=True):
        self.db.execute("INSERT OR IGNORE INTO config VALUES (?,?)", (k, value))
        prior = self.db.execute("SELECT v FROM config WHERE k=?", (k,)).fetchone()[0]
        if fixed and prior != value:
            raise ValueError(f"Checkpoint {k} does not match request")
        return prior

    def window(self, phase, predicate, stop):
        self.db.execute("INSERT OR IGNORE INTO windows(phase,predicate,stop,cursor) VALUES(?,?,?,?)",
                        # This repository was created 2026-11-25T15:20:46Z (GET /repos/<repo>).
                        (phase, predicate, stop, epoch("2026-11-25T00:00:00Z")))

    def timecheck(self, delay=0):
        if time.monotonic() + delay + 3 > self.end:
            raise TimeoutError("Job time budget exhausted; restore coverage.sqlite to resume")

    def search(self, query, page=1):
        params = parse.urlencode({"q": query, "per_page": 100, "sort": "created", "order": "asc",
                                  "page": page, "advanced_search": "true"})
        headers = {"Accept": "application/vnd.github+json", "User-Agent": "math-work-pr-path-preflight",
                   "X-GitHub-Api-Version": "2022-11-28"}
        if os.getenv("GH_TOKEN"):
            headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
        for attempt in range(5):
            self.timecheck()
            time.sleep(max(0., 2.1 - (time.monotonic() - self.last_request)))
            self.last_request = time.monotonic()
            req = request.Request("https://api.github.com/search/issues?" + params, headers=headers)
            try:
                with request.urlopen(req, timeout=55) as resp:
                    result = json.load(resp)
                if result.get("incomplete_results") is not False:
                    raise OSError("incomplete search result")
                return result
            except error.HTTPError as exc:
                if exc.code not in (403, 429, 500, 502, 503, 504):
                    raise
                delay = max(5 * (2 ** attempt), int(exc.headers.get("Retry-After", "0")))
                if exc.headers.get("X-RateLimit-Remaining") == "0":
                    delay = max(delay, int(exc.headers.get("X-RateLimit-Reset", "0")) - int(time.time()) + 2)
                if exc.code == 403 and not exc.headers.get("Retry-After") and exc.headers.get("X-RateLimit-Remaining") != "0":
                    raise
                last = f"HTTP {exc.code}"
                if exc.code>=500 and attempt>=1:
                    raise SplitWindow(last) from exc
            except (OSError, ValueError) as exc:
                delay, last = 5 * (2 ** attempt), str(exc)
                if attempt>=1:
                    raise SplitWindow(last) from exc
            print(f"Search retry {attempt+1}: {last}, wait {delay}s", flush=True)
            self.timecheck(delay)
            time.sleep(delay)
        raise RuntimeError(f"Search unavailable: {last}")

    def rows(self, response, phase, lo, hi):
        count, items = response.get("total_count"), response.get("items")
        if type(count) is not int or count < 0 or not isinstance(items, list):
            raise SplitWindow("Malformed GitHub search result")
        rows = []
        for row in items:
            number, created = row["number"], epoch(row["created_at"])
            if (row.get("repository_url") != f"https://api.github.com/repos/{REPO}"
                    or not row.get("pull_request") or type(number) is not int or number < 1
                    or not lo <= created <= hi):
                raise SplitWindow("Result outside requested repository or creation interval")
            rows.append((phase, number, created))
        return count, rows

    def enumerate(self, phase):
        while True:
            predicate, stop, lo, complete, pages, span = self.db.execute(
                "SELECT predicate,stop,cursor,complete,pages,span FROM windows WHERE phase=?", (phase,)).fetchone()
            if complete:
                return
            hi = min(stop, lo + span - 1)
            seconds = hi - lo + 1
            q = f"repo:{REPO} is:pr {predicate} created:{iso(lo)}..{iso(hi)}"
            try:
                count, rows = self.rows(self.search(q), phase, lo, hi)
                if count > 100 and seconds > 1:
                    # A capped page may be ordered arbitrarily. Ignore its sample, shrink the left
                    # interval to around 75 records, and retest. The remainder remains pending.
                    smaller = max(1, min(seconds // 2, seconds * 75 // count))
                    with self.db:
                        self.db.execute("UPDATE windows SET span=? WHERE phase=?", (smaller,phase))
                    continue
                if count > 1000:
                    raise RuntimeError("More than 1,000 PRs in one second; GitHub search cannot prove coverage")
                # Only a single dense timestamp requires ordinary pagination. All page counts must
                # agree, and the union must contain exactly count distinct PRs. Ordering is immaterial.
                for page in range(2, (count+99)//100+1):
                    next_count, extra = self.rows(self.search(q, page=page), phase, lo, hi)
                    if next_count != count:
                        raise SplitWindow("One-second result count changed while paging")
                    rows.extend(extra)
                if len(rows)!=count or len({r[1] for r in rows})!=count:
                    raise SplitWindow("Incomplete or duplicate PR rows in a count-bounded search window")
            except SplitWindow:
                if seconds <= 1:
                    raise
                smaller = max(1,seconds//2)
                with self.db:
                    self.db.execute("UPDATE windows SET span=? WHERE phase=?", (smaller,phase))
                print(f"{phase} narrowing creation window to {smaller}s", flush=True)
                continue
            # Completing [lo,hi] certifies a contiguous prefix. Lower/upper bounds are inclusive,
            # so the next interval begins at hi+1, independent of any record's sort position.
            following = hi + 1
            finished = hi == stop
            next_span = max(1,min(14400, seconds*3, max(1, seconds*82//max(count,1))))
            with self.db:
                self.db.executemany("INSERT INTO members VALUES(?,?,?)", rows)
                self.db.execute("INSERT INTO coverage_windows VALUES(?,?,?,?,?)",
                                (phase,lo,hi,count,iso(time.time())))
                self.db.execute("UPDATE windows SET cursor=?,span=?,pages=pages+1,complete=? WHERE phase=?",
                                (following,next_span,int(finished),phase))
            if pages % 20 == 0 or finished:
                print(f"{phase} completed window {pages+1}: {count} PRs; next UTC second={iso(following)}", flush=True)

    def refs(self):
        self.timecheck()
        advertised = git(["ls-remote", "--refs", REMOTE, "refs/pull/*/head"], timeout=200)
        by_pr = {}
        for line in advertised.decode().splitlines():
            sha, ref = line.split("\t")
            num = re.fullmatch(r"refs/pull/([1-9][0-9]*)/head", ref)
            if not num or not HEX.fullmatch(sha):
                raise ValueError("Unexpected advertised ref")
            by_pr[int(num[1])] = sha
        if not by_pr:
            raise ValueError("No PR heads advertised")
        rows = [(n, by_pr.get(n)) for (n,) in self.db.execute("SELECT DISTINCT number FROM members")]
        with self.db:
            self.db.executemany("INSERT OR REPLACE INTO heads VALUES(?,?)", rows)
            self.db.execute("INSERT OR REPLACE INTO config VALUES('tip_observed',?)", (iso(time.time()),))
        print(f"Resolved {sum(s is not None for _,s in rows)} of {len(rows)} heads", flush=True)

    def scan(self):
        missing = [s for (s,) in self.db.execute(
            "SELECT DISTINCT h.sha FROM heads h LEFT JOIN checked c ON c.sha=h.sha "
            "WHERE h.sha IS NOT NULL AND c.sha IS NULL")]
        if not missing:
            return
        with tempfile.TemporaryDirectory() as work:
            git(["init", "--bare", "-q"], cwd=work)
            git(["remote", "add", "origin", REMOTE], cwd=work)
            for offset in range(0, len(missing), self.batch):
                self.timecheck()
                group = missing[offset:offset+self.batch]
                fetch(work, group, "tree:0")
                with Reader(work) as rd:
                    roots = {s: commit_root(rd, s) for s in group}
                fetch(work, sorted(set(roots.values())), "tree:0")
                with Reader(work) as rd:
                    directories = {r: tree_entries(rd, r, {b"proofs"}).get(b"proofs", (None,None))
                                   for r in set(roots.values())}
                    if any(mode not in (None, b"40000") for mode,_ in directories.values()):
                        raise ValueError("proofs path is not a directory")
                need = [oid for oid in sorted({v for _,v in directories.values() if v})
                        if not self.db.execute("SELECT 1 FROM trees WHERE oid=?", (oid,)).fetchone()]
                if need:
                    # Directly requested trees are kept even with tree:0. No Lean blobs or other directories are needed.
                    fetch(work, need, "tree:0")
                with self.db, Reader(work) as rd:
                    for oid in need:
                        entries = tree_entries(rd, oid, NAMES)
                        hits = {"proofs/"+n.decode(): {"mode":mode.decode(),"object":value}
                                for n,(mode,value) in entries.items()}
                        self.db.execute("INSERT INTO trees VALUES(?,?)", (oid, json.dumps(hits, sort_keys=True)))
                    self.db.executemany("INSERT OR REPLACE INTO checked VALUES(?,?,?)",
                                        [(s,r,directories[r][1]) for s,r in roots.items()])
                print(f"Scanned {offset+len(group)}/{len(missing)} previously unchecked exact tips", flush=True)

    def report(self, failure):
        phases = [dict(zip(("phase","page_count","complete","next_cursor"), (p,n,bool(c),iso(t))))
                  for p,n,c,t in self.db.execute("SELECT phase,pages,complete,cursor FROM windows ORDER BY phase")]
        total = self.db.execute("SELECT COUNT(DISTINCT number) FROM members").fetchone()[0]
        unresolved = [n for (n,) in self.db.execute(
            "SELECT DISTINCT m.number FROM members m LEFT JOIN heads h USING(number) "
            "LEFT JOIN checked c ON c.sha=h.sha WHERE c.sha IS NULL ORDER BY m.number")]
        matches = [{"pr":n,"sha":s,"paths":json.loads(hits)} for n,s,hits in self.db.execute(
            "SELECT h.number,h.sha,t.hits FROM heads h JOIN checked c ON h.sha=c.sha "
            "JOIN trees t ON t.oid=c.proofs WHERE t.hits!='{}' ORDER BY h.number")]
        lower = epoch("2026-11-25T00:00:00Z")
        for entry in phases:
            label = entry["phase"]
            next_second, counted = lower, 0
            for lo, hi, count in self.db.execute(
                    "SELECT lo,hi,total FROM coverage_windows WHERE phase=? ORDER BY lo", (label,)):
                if lo != next_second or hi < lo:
                    failure = failure or f"Noncontiguous recorded coverage for {label}"
                next_second, counted = hi+1, counted+count
            cursor, stop = self.db.execute("SELECT cursor,stop FROM windows WHERE phase=?", (label,)).fetchone()
            observed = self.db.execute("SELECT COUNT(*) FROM members WHERE phase=?", (label,)).fetchone()[0]
            if cursor!=next_second or counted!=observed or (entry["complete"] and cursor!=stop+1):
                failure = failure or f"Recorded search counts or bounds do not reconcile for {label}"
            entry.update(enumerated_count=observed)
        done = (not failure and len(phases)==4 and all(p["complete"] for p in phases)
                and total>0 and not unresolved)
        target_hits = {f"proofs/{n.decode()}":[m["pr"] for m in matches if "proofs/"+n.decode() in m["paths"]]
                       for n in sorted(NAMES)}
        evidence = dict(repository=REPO,observed_from=iso(self.start),run_ended=iso(time.time()),
                        phase_windows=phases,enumerated=total,unresolved=unresolved,matches=matches,
                        paths=target_hits,coverage_complete=done,error=failure,
                        timing=dict(self.db.execute("SELECT k,v FROM config WHERE k IN ('tip_observed','refresh_stop')")),
                        criterion="Exact path in immutable PR head; inherited paths count conservatively. "
                                  "Indexed open PRs and seven days of merges, plus bounded refresh for indexed changes. "
                                  "GitHub's search index can lag live state; recheck at the moment of claim.")
        (self.out/"summary.json").write_text(json.dumps(evidence,indent=2)+"\n")
        print(json.dumps({k:evidence[k] for k in ("enumerated","coverage_complete","error","paths")}), flush=True)
        return done

    def run(self):
        failure = None
        try:
            self.enumerate("open")
            self.enumerate("merged")
            self.refs()
            self.scan()
            with self.db:
                until = int(self.config("refresh_stop", str(int(time.time())), fixed=False))
                self.window("open_refresh", f"is:open updated:{iso(self.start-120)}..{iso(until)}", until)
                self.window("merged_refresh", f"is:merged merged:{iso(self.start-120)}..{iso(until)}", until)
            self.enumerate("open_refresh")
            self.enumerate("merged_refresh")
            self.refs()
            self.scan()
        except Exception as exc:
            failure = f"{type(exc).__name__}: {exc}"
        complete = self.report(failure)
        self.db.close()
        return 0 if complete else 2


def fetch(work, shas, object_filter):
    if not all(HEX.fullmatch(s) for s in shas):
        raise ValueError("Invalid Git object name")
    git(["-c","protocol.version=2","-c","fetch.negotiationAlgorithm=noop","fetch","--quiet","--no-tags",
         "--no-write-fetch-head","--no-auto-maintenance","--depth=1","--filter="+object_filter,
         "--stdin","origin"], cwd=work, data=("\n".join(shas)+"\n").encode(), timeout=240)


class Reader:
    def __init__(self, work):
        self.proc = subprocess.Popen(["git","cat-file","--batch"],cwd=work,stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE,env=dict(os.environ,GIT_NO_LAZY_FETCH="1"))
    def __enter__(self):
        return self
    def __exit__(self, *exc):
        self.proc.stdin.close()
        self.proc.stdout.close()
        self.proc.wait()
    def get(self, sha, expected):
        self.proc.stdin.write(sha.encode()+b"\n")
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().split()
        if len(header)!=3 or header[0]!=sha.encode() or header[1]!=expected:
            raise ValueError(f"Missing or unexpected {expected!r} object {sha}")
        size = int(header[2])
        raw = self.proc.stdout.read(size)
        if len(raw)!=size or self.proc.stdout.read(1)!=b"\n":
            raise ValueError("Truncated Git object")
        return raw


def commit_root(reader, sha):
    line = reader.get(sha,b"commit").split(b"\n",1)[0]
    if not re.fullmatch(rb"tree [0-9a-f]{40}",line):
        raise ValueError("Commit omits valid root tree")
    return line[5:].decode()


def tree_entries(reader, sha, names):
    tree = reader.get(sha,b"tree")
    # Absence is conclusive without decoding unrelated names. Parse potential hits at exact entry
    # boundaries so that a substring inside another filename can never produce a false positive.
    if not any(b" "+name+b"\0" in tree for name in names):
        return {}
    out, off = {}, 0
    while off<len(tree):
        split = tree.index(b" ",off)
        term = tree.index(b"\0",split)
        name = tree[split+1:term]
        if term+21>len(tree): raise ValueError("Truncated tree entry")
        if name in names:
            out[name] = (tree[off:split],tree[term+1:term+21].hex())
        off=term+21
    return out


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--state",type=Path,default=Path("pr-path-coverage"))
    p.add_argument("--minutes",type=int,default=300)
    p.add_argument("--chunk",type=int,default=384)
    args=p.parse_args()
    if not (1<=args.chunk<=1024 and 1<=args.minutes<=350):
        p.error("chunk must be 1..1024 and minutes 1..350")
    raise SystemExit(Auditor(args.state,args.minutes*60,args.chunk).run())
