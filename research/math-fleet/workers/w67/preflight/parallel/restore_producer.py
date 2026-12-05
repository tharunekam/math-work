"""Resolve a completed, pinned producer once and stage its membership and SQLite artifacts."""
import argparse
from email.utils import parsedate_to_datetime
import hashlib
import http.client
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile
import time
from urllib import error, parse, request
import zipfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("pinned_census", HERE / "census.py")
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)
API = "https://api.github.com"
STAGES = ("heads.tsv", "summary.json", "census.sqlite")


class SecureRedirect(request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if parse.urlsplit(newurl).scheme != "https":
            raise ValueError("Artifact redirect must use HTTPS")
        hop = super().redirect_request(req, fp, code, msg, headers, newurl)
        if hop is not None and parse.urlsplit(req.full_url).netloc != parse.urlsplit(newurl).netloc:
            hop.remove_header("Authorization")
        return hop


def header_wait(headers, now, *, reset):
    delay = 0.0
    value = headers.get("Retry-After")
    if value:
        try:
            delay = max(0, int(value))
        except ValueError:
            delay = max(0, parsedate_to_datetime(value).timestamp()-now)
    value = headers.get("X-RateLimit-Reset")
    if reset and value:
        try:
            delay = max(delay, int(value)-now+2)
        except ValueError:
            pass
    return max(0,delay)


class GitHub:
    def __init__(self, token, minutes):
        self.token = token
        self.deadline = time.monotonic()+minutes*60
        self.next_core = 0.0
        self.open = request.build_opener(SecureRedirect()).open

    def wait(self, seconds, message):
        if time.monotonic()+seconds+1 >= self.deadline:
            raise TimeoutError(f"Resolver deadline before {message}")
        if seconds > 0:
            print(f"{message}; waiting {seconds:.0f} seconds", flush=True)
            time.sleep(seconds)

    def get(self, route, consume):
        if not route.startswith("/repos/") or route.startswith("//"):
            raise ValueError("Expected a repository API route")
        req = request.Request(API+route, headers={"Accept":"application/vnd.github+json",
            "X-GitHub-Api-Version":"2022-11-28", "User-Agent":"math-work-pinned-producer",
            "Authorization":"Bearer "+self.token})
        for attempt in range(8):
            self.wait(max(0,self.next_core-time.time()),"REST core availability")
            remaining = self.deadline-time.monotonic()
            try:
                with self.open(req,timeout=min(90, max(1, remaining))) as response:
                    if response.headers.get("X-RateLimit-Remaining")=="0":
                        self.next_core = time.time()+header_wait(response.headers,time.time(),reset=True)
                    return consume(response)
            except error.HTTPError as exc:
                with exc:
                    detail = exc.read(4096).lower()
                    primary = exc.headers.get("X-RateLimit-Remaining")=="0"
                    limit = exc.code==429 or (exc.code==403 and (primary or exc.headers.get("Retry-After")
                            or b"rate limit" in detail or b"abuse detection" in detail))
                    transient = exc.code in (408,425,500,502,503,504)
                    if not limit and not transient:
                        raise RuntimeError(f"Producer endpoint returned HTTP {exc.code}") from None
                    delay = header_wait(exc.headers,time.time(),reset=primary or (
                        limit and not exc.headers.get("Retry-After")))
                    delay = max(delay,min(600, (60 if limit else 5)*2**attempt))
                    why = f"HTTP {exc.code} {'rate limit' if limit else 'transient failure'}"
            except (error.URLError,TimeoutError,ConnectionError,http.client.IncompleteRead,
                    http.client.RemoteDisconnected,json.JSONDecodeError,zipfile.BadZipFile) as exc:
                delay = min(300,5*2**attempt)
                why = type(exc).__name__
            if attempt==7:
                raise RuntimeError(f"Producer request retry budget exhausted ({why})")
            self.wait(delay,why)
        raise AssertionError("Unreachable retry exit")

    def json(self, route):
        return self.get(route,json.load)

    def archive(self, route, dest, artifact):
        def read(response):
            h = hashlib.sha256()
            with dest.open("wb") as out:
                while block:=response.read(1024*1024):
                    if time.monotonic()>=self.deadline:
                        raise TimeoutError("Archive download deadline")
                    out.write(block)
                    h.update(block)
            size=dest.stat().st_size
            published=artifact.get("digest")
            if (response.headers.get("Content-Length") and size!=int(response.headers["Content-Length"])
                    or type(artifact.get("size_in_bytes")) is int and size!=artifact["size_in_bytes"]
                    or published and published!="sha256:"+h.hexdigest()):
                raise zipfile.BadZipFile("Partial or mismatched producer archive")
            if not zipfile.is_zipfile(dest):
                raise zipfile.BadZipFile("Producer download is not a zip")
        self.get(route,read)


def fetch(source, out, database, client, initial_wait=120):
    req = census.source_request(source)
    run,attempt = req["run"],req["attempt"]
    repo = os.environ["GITHUB_REPOSITORY"]
    if repo!="tharunekam/math-work":
        raise ValueError("Unexpected producer Actions repository")
    run_route=f"/repos/{repo}/actions/runs/{run}"
    tag=f"w67-census-members-{run}-{attempt}"
    client.wait(initial_wait,"Initial producer wait")
    poll=90
    while True:
        record=client.json(f"{run_route}/attempts/{attempt}")
        if (record.get("id")!=run or record.get("run_attempt")!=attempt
                or record.get("repository",{}).get("full_name")!=repo
                or record.get("path")!=".github/workflows/w67-census-members.yml"
                or record.get("head_branch")!="research/math-fleet/w67"):
            raise ValueError("Unexpected membership producer, branch, run or attempt")
        if record.get("status")=="completed":
            if record.get("conclusion")!="success":
                raise RuntimeError(f"Producer attempt concluded {record.get('conclusion')}")
            break
        if record.get("status") not in ("queued","in_progress","waiting","requested","pending"):
            raise ValueError("Unknown producer status")
        client.wait(poll,"Producer still active")
        poll=min(600,2*poll)
    # The run-specific endpoint also accepts the exact case-sensitive name.
    query=parse.urlencode({"name":tag,"per_page":100})
    for listing in range(3):
        items=[]
        page=1
        while True:
            data=client.json(f"{run_route}/artifacts?{query}&page={page}")
            rows=data["artifacts"]
            items.extend(x for x in rows if x.get("name")==tag)
            if len(rows)<100 or 100*page>=data["total_count"]:
                break
            page+=1
        if items:
            break
        if listing<2:
            client.wait(20*2**listing,"Completed producer artifact not yet indexed")
    if len(items)!=1:
        raise ValueError("Missing or ambiguous producer archive for exact attempt")
    art=items[0];aid=art.get("id");owned=art.get("workflow_run")
    if (art.get("expired") is not False or type(aid) is not int or aid<=0
            or owned and owned.get("id")!=run):
        raise ValueError("Expired or invalid producer artifact identity")
    with tempfile.TemporaryDirectory() as tmp:
        staging=Path(tmp);raw=staging/"producer.zip"
        client.archive(f"/repos/{repo}/actions/artifacts/{aid}/zip",raw,art)
        with zipfile.ZipFile(raw) as archive:
            for name in STAGES:
                if archive.namelist().count(name)!=1:
                    raise ValueError(f"Producer archive does not contain exactly one {name}")
                with archive.open(name) as src, (staging/name).open("wb") as dst:
                    shutil.copyfileobj(src,dst)
        pins,checksum=census.pin_manifest(staging,req)
        db_hash=census.file_digest(staging/"census.sqlite")
        out.mkdir(parents=True,exist_ok=False)
        database.mkdir(parents=True,exist_ok=False)
        for name in STAGES:
            shutil.copyfile(staging/name,(database if name=="census.sqlite" else out)/name)
    with open(os.environ["GITHUB_OUTPUT"],"a") as stream:
        stream.write(f"heads_sha256={checksum}\nsqlite_sha256={db_hash}\n")
    print(f"Resolved artifact {aid} ({tag}): {len(pins)} PR/head pairs, SHA256 {checksum}",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--request",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--database",required=True,type=Path)
    p.add_argument("--minutes",type=int,default=125)
    p.add_argument("--initial-wait",type=int,default=120)
    args=p.parse_args()
    if not 1<=args.minutes<=180 or not 0<=args.initial_wait<=900:
        p.error("Invalid wait budget")
    fetch(args.request,args.out,args.database,GitHub(os.environ["GH_TOKEN"],args.minutes),args.initial_wait)
