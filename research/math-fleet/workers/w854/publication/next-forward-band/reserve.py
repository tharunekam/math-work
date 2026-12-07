"""Check current ownership of the second A247824 forward band, then reserve its two refs atomically."""
import atexit
import base64
import sys
import concurrent.futures
import contextlib
import datetime
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import zipfile

repo = Path.cwd()
folder = repo / "research/math-fleet/workers/w854/publication/next-forward-band"
shared = repo / "priority-snapshot/research/math-fleet/workers/w844/priority/audit.py"
target = "OeisA247824.conjecture_2.R2.H2.R1.H2"
parent = "OeisA247824.conjecture_2.R2.H2.R1"
path = "proofs/" + target + ".lean"
approval = {"problem": target, "parent_blob": "3587af24ceed961c4b95d19f214bbf089f3fa1bb",
            "source": "Wrosoly #118922, formalizing the forward condition for Khai-Hoan Nguyen-Dang's published counterexample"}
helpers = {}
exec(compile(shared.read_text(encoding="utf-8").split("\ntasks={", 1)[0], str(shared), "exec"), helpers)
helpers["IDS"] = [target]
helpers["names"] = {target.lower(): target}
identifier = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(target) + r"(?=\.|[^A-Za-z0-9_]|$)", re.I)
helpers["pattern"] = identifier
file_pattern = re.compile(r"^(?:proofs|reductions)/" + re.escape(target) + r"(?:\.[RH]\d+)*\.lean$")
helpers["relevant"] = lambda names: [[target, name] for name in names if file_pattern.fullmatch(name)]
data = helpers["result"]
site = helpers["site"]
github = helpers["github"]
gql = helpers["gql"]
report = {"target": target, "observed_start": datetime.datetime.now(datetime.timezone.utc).isoformat(),
          "conflicts": [], "errors": []}
out = repo / "next-band-priority.json"

def git(*args, inp=None, env=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=inp, text=True, env=env).strip()

def save():
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

atexit.register(save)

def record_error(typ, error, trace):
    report["errors"].append(["unexpected", typ.__name__, str(error)[:3000]])
    save()
    sys.__excepthook__(typ, error, trace)
sys.excepthook = record_error

def hits(paths):
    return sorted({p for p in paths if isinstance(p, str) and file_pattern.fullmatch(p)})

def block(kind, details):
    if details:
        report["conflicts"].append({"kind": kind, "evidence": details})
        print("REVIEW", kind, str(details)[:1500], flush=True)

ledger_cursor = 0
ledger_hash = None
ledger_paths = set()
ledger_records = []

def desk():
    direct = "https://lefttosolve.com"
    def read(endpoint, **params):
        url = direct + endpoint + ("?" + helpers["urllib"].parse.urlencode(params) if params else "")
        req = helpers["urllib"].request.Request(url, headers={"User-Agent": "math-work-proof-priority-audit/1.0", "Accept": "application/json"})
        with helpers["urllib"].request.urlopen(req, timeout=35) as response:
            return json.load(response)
    card, board = read("/api/problems/" + target), read("/api/desk/board", problem=target)
    root_card = read("/api/problems/OeisA247824.conjecture_2")
    report["root_prize_context"] = {key: root_card.get(key) for key in ("id","prize","solved","solution","source","kind")}
    assert card.get("id") == target and "solved" in card and isinstance(board.get("notes"), list), (card, board)
    # Discover every actual signed child or reduction by name, including high
    # reduction ordinals. Later passes continue the append-only receipt log.
    global ledger_cursor, ledger_hash
    page_size = 500
    while True:
        try:
            listing = read("/api/receipts", after=ledger_cursor, limit=page_size)
        except helpers["urllib"].error.HTTPError as failure:
            if failure.code == 400 and page_size > 100:
                page_size = 100; continue
            if failure.code == 429:
                time.sleep(max(60,int(failure.headers.get("Retry-After","60"))))
                listing = read("/api/receipts", after=ledger_cursor, limit=page_size)
            else:
                raise
        if isinstance(listing,list): rows=listing
        else:
            assert isinstance(listing,dict)
            rows=next((listing[k] for k in ("receipts","entries","items","rows") if isinstance(listing.get(k),list)),None)
            assert rows is not None, ("unrecognized receipt layout",tuple(listing))
        head = listing.get("head", {}) if isinstance(listing,dict) else {}
        if not rows:
            assert ledger_cursor >= int(head.get("seq", ledger_cursor)), (ledger_cursor,head)
            break
        for row in rows:
            assert isinstance(row,dict) and isinstance(row.get("seq"),int) and row["seq"]==ledger_cursor+1, (ledger_cursor,row.get("seq"))
            line=row["line"]
            fields=line.split()
            assert len(fields)==10 and fields[0]=="r1" and int(fields[1])==row["seq"], (row["seq"],fields[:2])
            digest=hashlib.sha256(line.encode("utf-8")).hexdigest()
            assert row["entryHash"]==digest and (ledger_hash is None or fields[-1]==ledger_hash), row["seq"]
            ledger_cursor,ledger_hash=row["seq"],digest
            filename=fields[4]
            if file_pattern.fullmatch(filename):
                ledger_paths.add(filename)
                ledger_records.append({"seq":ledger_cursor,"path":filename,"handle":fields[3],"gitBlob":fields[5],
                                       "entryHash":digest,"receivedAt":fields[2],"batchId":fields[7],"line":line})
        if ledger_cursor==head.get("seq"):
            assert ledger_hash==head["hash"]
            break
        if ledger_cursor//page_size % 30 == 0:
            print("RECEIPT_INDEX",ledger_cursor,len(ledger_paths),flush=True)
    report["signed_family_history"]={"through_seq":ledger_cursor,"through_hash":ledger_hash,"paths":sorted(ledger_paths),"entries":ledger_records}
    assert ledger_cursor>55137
    queries = sorted(ledger_paths | {path, "reductions/" + target + ".R1.lean"})
    signed = read("/api/queue", view="earliest", paths=",".join(queries))
    pending = [read("/api/pending", view="earliest", by=name, paths=",".join(queries)) for name in ("tharunekam", "julianibarz")]
    assert signed.get("enabled") and signed.get("live") and isinstance(signed.get("earliest"), dict)
    assert all(isinstance(p.get("earliest"), dict) and p.get("asOf") for p in pending)
    report["public"] = {"card": card, "desk": board, "signed": signed, "pending": pending, "paths": queries}
    block("signed", signed["earliest"])
    block("pending", [p["earliest"] for p in pending if p["earliest"]])
    block("solved or blocked", [k for k in ("solved","solution","blocked","refuted") if card.get(k)])
    block("live desk team", board.get("team") or card.get("liveAgents"))
    # A mathematical note is not itself a claim. Retain its text for attribution and review.
    if board["notes"]:
        block("desk history for review", board["notes"])
    return card

def physical():
    if Path("canonical").exists():
        local = Path("canonical")
        subprocess.run(["git","-C",str(local),"fetch","--depth=1","--quiet","--no-tags","--filter=blob:none","origin",
                        "+refs/heads/main:refs/heads/primary"], check=True)
        sha = subprocess.check_output(["git","-C",str(local),"rev-parse","refs/heads/primary"],text=True).strip()
        pre = "reductions/" + parent + ".lean"
        def entry(filename):
            return subprocess.check_output(["git","-C",str(local),"ls-tree","-r",sha,"--",filename],text=True).strip()
        data["canonical"] = {"head":sha,"paths":{target:{"target":path,"target_tree_entry":entry(path),
                                "prerequisite_candidate":pre,"prerequisite_entry":entry(pre)}}}
    else:
        helpers["canonical"]()
    result = data["canonical"]
    exact = result["paths"][target]
    assert approval["parent_blob"] in exact["prerequisite_entry"]
    local = Path("canonical")
    sha = result["head"]
    listing = subprocess.check_output(["git","-C",str(local),"ls-tree","-r",sha,"--","proofs","reductions"], text=True)
    related = []
    for line in listing.splitlines():
        meta, name = line.split("\t",1)
        if name.startswith(("proofs/OeisA247824.conjecture_2.R2.H2", "reductions/OeisA247824.conjecture_2.R2.H2")):
            related.append([name, meta.split()[2]])
    needed = [(name, blob) for name, blob in related if name.endswith(".lean")]
    by_blob = {blob for _, blob in needed}
    if by_blob:
        subprocess.run(["git","-C",str(local),"-c","fetch.negotiationAlgorithm=noop","fetch","--quiet","--no-write-fetch-head",
                        "--no-tags","origin",*sorted(by_blob)], check=True)
    direct, rules = set(), {}
    for name, blob in needed:
        src = subprocess.check_output(["git","-C",str(local),"cat-file","blob",blob]).decode()
        ident = name.split("/")[1][:-5]
        if name.startswith("proofs/"):
            if re.search(r"\btheorem\s+OMA\.solution\s*:",src):
                direct.add(ident)
            else:
                assert re.search(r"\btheorem\s+OMA\.disproof\s*:", src), name
        else:
            children = re.findall(r"(?m)^\s*(?:noncomputable\s+)?def\s+(H\d+)\s*:\s*Prop\s*:=",src)
            assert len(children) in (2,3,4), (name,children)
            rules[ident] = [ident + "." + child for child in children]
    closed = set(direct)
    while True:
        new = {rule.rsplit(".R",1)[0] for rule, children in rules.items() if all(child in closed for child in children)}
        if new <= closed:
            break
        closed.update(new)
    report["canonical"] = {"head":sha,"exact":exact,"family_files":related,"positive":sorted(direct),"rules":rules,"closed":sorted(closed)}
    block("existing candidate-family work on canonical", hits(name for name, _ in related))
    block("stronger forward statement already closed", sorted(closed & {target, "OeisA247824.conjecture_2.R2.H2"}))
    return sha

def inspect_ancestor_claims(snapshot, own_blob=None):
    from collections import defaultdict
    origins = defaultdict(list)
    for ref, sha in snapshot["refs"]:
        worker = re.search(r"/(w\d+)$", ref)
        if worker:
            queries = ["research/math-fleet/workers/" + worker[1] + "/CLAIM.json"]
        elif ref.endswith("/registry"):
            queries = ["research/agent-operations/CONTROL.json"]
        elif ref.endswith("/control"):
            queries = ["research/math-fleet/CONTROL.json"]
        else:
            continue
        for line in subprocess.check_output(["git","-C","fleet","ls-tree","-r",sha,"--",*queries],text=True).splitlines():
            meta, name = line.split("\t",1)
            origins[meta.split()[2]].append([ref,name])
    active = {"IN_PROGRESS","ACTIVE","CLAIMED","LEASED","RESERVED","READY_FOR_PUBLISH","SUBMITTED",
              "READY_FOR_REVIEW","VERIFYING","SOLVING","WORKING","PENDING"}
    ancestors = {"OeisA247824.conjecture_2","OeisA247824.conjecture_2.R2","OeisA247824.conjecture_2.R2.H2",parent,target}
    def ids(value):
        if not isinstance(value,str): return False
        value=value.removesuffix(".lean").rsplit("/",1)[-1]
        return value in ancestors or value.startswith(target+".")
    def claims(value, context=None):
        if isinstance(value,list):
            for z in value: yield from claims(z, context)
        if not isinstance(value,dict): return
        state = value.get("status",value.get("state"))
        if isinstance(state,str) and state.upper() in active and (
                ids(context) or any(ids(value.get(k)) for k in ("problem_id","problem","id","site_id","target","path","task_id"))):
            yield {k:value[k] for k in ("worker","branch","owner","status","state","problem_id","problem","id","target","path","scope") if k in value}
        for k,z in value.items():
            if isinstance(z,(dict,list)): yield from claims(z, k)
    found=[]
    for blob, labels in origins.items():
        if blob == own_blob:
            continue
        raw=subprocess.check_output(["git","-C","blobs","cat-file","blob",blob])
        try: value=json.loads(raw)
        except (ValueError,UnicodeError): continue
        for item in claims(value): found.append({"blob":blob,"origins":labels,"record":item})
    report.setdefault("active_ancestor_claim_checks",[]).append({"ignored_own_blob":own_blob,"found":found})
    block("active work at the target, a descendant or a covering forward parent",found)

def refresh_forks():
    for owner, prior in list(report["forks"].items()):
        lines=subprocess.check_output(["git","ls-remote","--heads","https://github.com/"+owner+"/open-math-agents.git"],text=True)
        current={line.split()[1].removeprefix("refs/heads/"):line.split()[0] for line in lines.splitlines()}
        before={name.removeprefix("refs/heads/snap/"):sha for name,sha in prior["refs"]}
        changed={name:sha for name,sha in current.items() if before.get(name)!=sha}
        checks=[]
        local=Path("fork-"+owner)
        unique=set(changed.values())
        if unique:
            subprocess.run(["git","-C",str(local),"fetch","--quiet","--no-tags","--depth=1","--filter=blob:none",
                            "origin",*sorted(unique)], check=True)
        for name,sha in changed.items():
            lines=subprocess.check_output(["git","-C",str(local),"ls-tree","-r","--name-only",sha,"--","proofs","reductions"],text=True)
            found=hits(lines.splitlines())
            checks.append([name,sha,found])
            block(owner+" concurrent submission branch",found)
        report.setdefault("fork_refreshes",[]).append({"owner":owner,"refs":len(current),"changed":checks})

def branches():
    helpers["workers"]()
    w = data["workers"]
    report["workers"] = w
    inspect_ancestor_claims(w)
    block("worker file paths", w["path_hits"][target])
    # Evidence/registry references can be historical. All origin/context data remains available for classification.
    block("worker tracking references for review", w["content_hits"][target])
    for owner in ("tharunekam", "Wrosoly", "connoranderson", "VestigeClub", "tushargupta-hy"):
        helpers["scan_fork"](owner)
        result = data["fork_" + owner]
        report.setdefault("forks", {})[owner] = result
        block(owner + " fork paths", result["hits"][target])
        save()

def batch_cache():
    with tempfile.TemporaryFile() as content:
        subprocess.run(["gh","api","repos/tharunekam/math-work/actions/artifacts/15947588488/zip"],stdout=content,check=True)
        content.seek(0)
        assert hashlib.file_digest(content, "sha256").hexdigest() == "f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28"
        content.seek(0)
        with zipfile.ZipFile(content) as archive:
            members = [p for p in archive.namelist() if p.endswith("current-changed-paths.jsonl.gz")]
            assert len(members) == 1
            compressed = archive.read(members[0])
    assert hashlib.sha256(compressed).hexdigest() == "6a5bd4be847f4c2b6ac612233a5e177ce426dc5be8074b747b2ace0095d9ac83"
    cache = {}
    for line in gzip.GzipFile(fileobj=io.BytesIO(compressed)):
        item = json.loads(line)
        paths = item["paths"]
        flattened = [name for p in paths for name in ([p] if isinstance(p,str) else p)]
        cache[int(item["pr"]),item["head"]] = hits(flattened)
    assert len(cache) == 6464
    # The first projection was collected through December 5. Reuse later complete
    # head/base-bound path arrays from the W844 audit, without trusting old hits
    # for a different target.
    receipt_root = repo / "priority-snapshot/research/math-fleet/workers/w844/priority"
    used = 0
    def include(records):
        nonlocal used
        for row in records:
            if not isinstance(row,dict): continue
            paths = row.get("paths")
            if not isinstance(paths,list) or not all(isinstance(p,list) and len(p)==2 for p in paths): continue
            before, after = row.get("before"), row.get("after")
            if isinstance(before,dict) and isinstance(after,dict) and row.get("complete"):
                if before.get("head")!=after.get("head") or before.get("base")!=after.get("base"): continue
                if before.get("changed")!=len(paths) or after.get("changed")!=len(paths): continue
                n,head = row.get("number"),before["head"]
            elif all(row.get(k) for k in ("n","h","b","common")):
                n,head = row["n"],row["h"]
            else: continue
            if not isinstance(n,int) or not isinstance(head,str) or not re.fullmatch(r"[a-f0-9]{40}",head): continue
            cache[n,head]=hits(name for pair in paths for name in pair)
            used += 1
    for f in sorted(receipt_root.rglob("*.json")):
        if f.stat().st_size>50000000: continue
        try: v=json.loads(f.read_bytes())
        except (UnicodeError, ValueError): continue
        if not isinstance(v,dict): continue
        if isinstance(v.get("projection"),dict): v=v["projection"]
        if isinstance(v.get("records"),list) and v.get("errors")==[] and v.get("count")==len(v["records"]):
            include(v["records"])
        if isinstance(v.get("results"),list):
            include([r for r in v["results"] if isinstance(r,dict) and r.get("complete") and r.get("before") and r.get("after")])
    report["cache"]={"original_versions":6464,"version_maps_read":used,"unique_versions":len(cache)}
    return cache

def stamp(second):
    return datetime.datetime.fromtimestamp(second,datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

current_cache = {}

def prs(cache, delta_since=None):
    started = int(time.time())
    enumeration = """query($q:String!, $cursor:String){search(query:$q,type:ISSUE,first:100,after:$cursor){
      issueCount pageInfo{hasNextPage endCursor} nodes{... on PullRequest{
      id number title headRefOid baseRefOid changedFiles state}}}}"""
    entries = {}
    def roster(field, low, high):
        windows = [(low, high)]
        while windows:
            a,b = windows.pop()
            query = "repo:lefttosolve2/open-math-agents is:pr is:open [batch] in:title " + field + ":" + stamp(a) + ".." + stamp(b)
            try:
                page = gql(enumeration, q=query, cursor=None)["data"]["search"]
            except Exception as graphql_error:
                print("REST_MEMBERSHIP_FALLBACK",stamp(a),stamp(b),str(graphql_error)[:160],flush=True)
                result=github("/search/issues",{"q":query,"per_page":100,"page":1})
                assert not result["incomplete_results"]
                if result["total_count"]>850:
                    assert a<b
                    mid=(a+b)//2; windows.extend([(a,mid),(mid+1,b)]); continue
                pages=[result]
                for number in range(2,(result["total_count"]+99)//100+1):
                    pages.append(github("/search/issues",{"q":query,"per_page":100,"page":number}))
                rows={z["number"]:z for pg in pages for z in pg["items"]}
                if len(rows)!=result["total_count"]:
                    assert a<b
                    mid=(a+b)//2; windows.extend([(a,mid),(mid+1,b)]); continue
                for number,r in rows.items():
                    if not re.search(r"\[batch\]",r["title"],re.I): continue
                    p=github("/repos/lefttosolve2/open-math-agents/pulls/"+str(number))
                    if p["state"]!="open": continue
                    entries[number]={"id":p["node_id"],"number":number,"title":p["title"],"state":"OPEN",
                                     "headRefOid":p["head"]["sha"],"baseRefOid":p["base"]["sha"],"changedFiles":p["changed_files"]}
                continue
            if page["issueCount"] > 850:
                assert a < b
                mid = (a+b)//2
                windows.extend([(a,mid),(mid+1,b)])
                continue
            while True:
                for node in page["nodes"]:
                    if node and re.search(r"\[batch\]",node["title"],re.I):
                        entries[node["number"]] = node
                if not page["pageInfo"]["hasNextPage"]:
                    break
                page = gql(enumeration,q=query,cursor=page["pageInfo"]["endCursor"])["data"]["search"]
    if delta_since is None:
        roster("created", 1577836800, started)
    else:
        roster("updated", delta_since - 120, started)
    def record_connections(rows):
        if not rows: return
        query = """query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{number headRefOid baseRefOid changedFiles state
            files(first:100){totalCount pageInfo{hasNextPage}nodes{path changeType}}}}}"""
        try:
            reply = gql(query,ids=[row["id"] for row in rows])["data"]["nodes"]
            assert len(reply)==len(rows) and all(reply)
        except Exception:
            if len(rows)==1:
                row=rows[0]; n=row["number"]
                p=github("/repos/lefttosolve2/open-math-agents/pulls/"+str(n))
                if p["state"]!="open": return
                try:
                    names=[]; count=0
                    for ordinal in range(1,(p["changed_files"]+9)//10+1):
                        files=github("/repos/lefttosolve2/open-math-agents/pulls/"+str(n)+"/files",{"per_page":10,"page":ordinal})
                        count+=len(files)
                        names.extend(name for f in files for name in (f["filename"],f.get("previous_filename")) if name)
                    check=github("/repos/lefttosolve2/open-math-agents/pulls/"+str(n))
                    assert count==p["changed_files"] and check["head"]["sha"]==p["head"]["sha"] and check["base"]["sha"]==p["base"]["sha"]
                    found=hits(names)
                except Exception:
                    sha=p["head"]["sha"]
                    subprocess.run(["git","-C","canonical","fetch","--no-tags","--quiet","--depth=1","--filter=blob:none","origin",sha],check=True)
                    proof_names=subprocess.check_output(["git","-C","canonical","ls-tree","-r","--name-only",sha,"--","proofs","reductions"],text=True)
                    found=hits(proof_names.splitlines())
                    report.setdefault("head_tree_recoveries",[]).append([n,sha,len(proof_names.splitlines()),found])
                cache[n,p["head"]["sha"]]=found
                entries[n].update(headRefOid=p["head"]["sha"],baseRefOid=p["base"]["sha"])
                return
            mid=len(rows)//2
            record_connections(rows[:mid]); record_connections(rows[mid:]); return
        for old,new in zip(rows,reply):
            assert old["number"] == new["number"]
            if new["state"]!="OPEN": continue
            fc = new["files"]
            if fc["pageInfo"]["hasNextPage"] or any(row["changeType"]=="RENAMED" for row in fc["nodes"]):
                files = []
                page = 1
                while True:
                    group = github("/repos/lefttosolve2/open-math-agents/pulls/"+str(new["number"])+"/files",{"per_page":20,"page":page})
                    files+=group
                    if len(group)<20: break
                    page+=1
                after=github("/repos/lefttosolve2/open-math-agents/pulls/"+str(new["number"]))
                assert after["head"]["sha"]==new["headRefOid"] and after["base"]["sha"]==new["baseRefOid"]
                assert len(files)==new["changedFiles"]
                names=[name for row in files for name in (row["filename"],row.get("previous_filename")) if name]
            else:
                assert len(fc["nodes"])==fc["totalCount"]==new["changedFiles"]
                names=[row["path"] for row in fc["nodes"]]
            cache[new["number"],new["headRefOid"]]=hits(names)
            entries[new["number"]].update(headRefOid=new["headRefOid"],baseRefOid=new["baseRefOid"])
    def project():
        pending=[entry for n,entry in entries.items() if (n,entry["headRefOid"]) not in cache]
        for i in range(0,len(pending),20):
            record_connections(pending[i:i+20])
            if i%200==0: print("BATCH_FILE_MAPS",i,len(pending),flush=True)
    project()
    current_through = int(time.time())
    roster("updated",started-120,current_through)
    project()
    # Some rows may have closed between the listing and the pinned file read; retain their fresh status.
    records=[]
    for n,row in entries.items():
        k=(n,row["headRefOid"])
        if k not in cache:
            status=github("/repos/lefttosolve2/open-math-agents/pulls/"+str(n))
            assert status["state"]!="open",(n,status["state"])
            continue
        records.append([n,row["headRefOid"],row["baseRefOid"],cache[k]])
    found=[row for row in records if row[3]]
    report["open_batch" if delta_since is None else "post_claim_updated_batches"]={"started":stamp(started),"finished":stamp(time.time()),"search_through_epoch":current_through,"current_versions":records,
                          "examined":len(records),"hits":found}
    block("open batch files",found)
    results=github("/search/issues",{"q":'repo:lefttosolve2/open-math-agents is:pr is:open "'+target+'"',"per_page":100})
    assert not results["incomplete_results"] and results["total_count"]==len(results["items"])
    ordinary=[(p["number"],p["title"]) for p in results["items"] if identifier.search(p["title"]+" "+(p.get("body") or ""))]
    block("open ordinary title/body",ordinary)

def read_all():
    with concurrent.futures.ThreadPoolExecutor(3) as ex:
        futures={name:ex.submit(fn) for name,fn in (("site",desk),("canonical",physical),("fleet_forks",branches))}
        for name,ft in futures.items():
            try: ft.result()
            except Exception as err: report["errors"].append([name,repr(err)])
    save()
    if report["conflicts"] or report["errors"]:
        raise RuntimeError("Original public/worker/fork/canonical evidence needs review")
    current_cache.update(batch_cache())
    prs(current_cache)
    refresh_forks()
    physical()
    desk()
    save()
    if report["conflicts"] or report["errors"]:
        raise RuntimeError("Open filing or public ownership needs review")
    return {"upstream":report["canonical"]["head"],"current_fleet_refs":len(report["workers"]["refs"]),
            "all_open_batches_checked":report["open_batch"]["examined"],"parent_blob":approval["parent_blob"],
            "public_team":report["public"]["desk"].get("team"),"tracker_blobs":report["workers"]["unique_tracker_blobs"],
            "verified_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}

git("config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
git("config","user.name","github-actions[bot]")
guard="refs/heads/research/math-fleet/reservations/lefttosolve/"+target
with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
    fresh=read_all()
    prior_checked = report["open_batch"]["search_through_epoch"]
    index_env=dict(os.environ,GIT_INDEX_FILE=str(Path(tmp)/"claim-index"))
    for attempt in range(4):
        refs=git("ls-remote","--heads","origin","refs/heads/research/math-fleet/w*")
        used=[int(m[1]) for line in refs.splitlines() if (m:=re.search(r"/w(\d+)$",line))]
        worker=f"w{max(used)+1:02d}"
        worker_ref="refs/heads/research/math-fleet/"+worker
        assert not git("ls-remote","--heads","origin",guard), "target reservation exists"
        git("fetch","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/main")
        base=git("rev-parse","FETCH_HEAD")
        git("read-tree",base,env=index_env)
        task={"worker":worker,"branch":worker_ref.removeprefix("refs/heads/"),"status":"IN_PROGRESS",
              "problem_id":target,"problem_url":"https://www.lefttosolve.com/p/"+target,"target":path,
              "claimed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"upstream":"lefttosolve2/open-math-agents:main",
              "upstream_base":fresh["upstream"],"registered_parent_blob":approval["parent_blob"],
              "scope":"The lower bound after 850 forward rank-trap iterations, for each of k=20,21,22,23.",
              "credit":{"reduction":"@Wrosoly #118922","counterexample":"Khai-Hoan Nguyen-Dang","conjecture":"Zhi-Wei Sun"},
              "prior_audit":approval,"fresh_checks":fresh}
        body=json.dumps(task,indent=2)+"\n"
        blob=git("hash-object","-w","--stdin",inp=body)
        rel=f"research/math-fleet/workers/{worker}/CLAIM.json"
        git("update-index","--add","--cacheinfo","100644",blob,rel,env=index_env)
        tree=git("write-tree",env=index_env)
        head=git("commit-tree",tree,"-p",base,"-m","A247824: claim the exact four-slope forward prime-count trap for "+worker)
        push=subprocess.run(["git","-C",str(repo),"push","--atomic","--force-with-lease="+guard+":","--force-with-lease="+worker_ref+":","origin",head+":"+guard,head+":"+worker_ref],capture_output=True,text=True)
        if push.returncode==0: break
        if git("ls-remote","--heads","origin",guard): raise RuntimeError("another worker reserved the target")
        if not git("ls-remote","--heads","origin",worker_ref): raise RuntimeError(push.stderr[-1200:])
    else: raise RuntimeError("worker-number contention persisted")
    back=git("ls-remote","--heads","origin",worker_ref,guard)
    assert sorted(line.split()[0] for line in back.splitlines())==[head,head]
    os.mkdir("post")
    os.chdir("post")
    foreign_paths, foreign_claims = [], []
    try:
        helpers["workers"]()
        equality=data["workers"]
        inspect_ancestor_claims(equality, blob)
        own_refs = {"refs/heads/workers/" + worker,
                    "refs/heads/workers/reservations/lefttosolve/" + target}
        foreign_paths = [row for row in equality["path_hits"][target] if row[0] not in own_refs]
        foreign_claims = [hit for hit in equality["content_hits"][target] if hit["blob"] != blob]
    except Exception as err:
        report["errors"].append(["post-claim worker refresh", repr(err)])
    # Seal the interval between the live read and the atomic claim. The preceding
    # workspaces are one directory above the new post-claim worker scan.
    with contextlib.chdir(".."):
        try:
            prs(current_cache, prior_checked)
            refresh_forks()
            physical()
            desk()
        except Exception as err:
            report["errors"].append(["post-reservation", repr(err)])
    report["reservation"] = {"worker":worker,"ref":worker_ref,"target_ref":guard,"commit":head,
                             "both_refs":back.splitlines(),"foreign_paths":foreign_paths,"foreign_claims":foreign_claims}
    save()
    if foreign_paths or foreign_claims or report["conflicts"] or report["errors"]:
        task["status"] = "YIELDED"
        task["yielded_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        task["concurrent_paths"] = foreign_paths
        task["concurrent_claims"] = foreign_claims
        task["other_post_claim_conflicts"] = report["conflicts"]
        task["post_claim_errors"] = report["errors"]
        released_blob = git("hash-object", "-w", "--stdin", inp=json.dumps(task, indent=2) + "\n")
        git("update-index", "--add", "--cacheinfo", "100644", released_blob, rel, env=index_env)
        released_tree = git("write-tree", env=index_env)
        released_head = git("commit-tree", released_tree, "-p", head, "-m",
                            "A247824: yield a concurrent forward-trap claim before proof work")
        git("push", "--atomic", "--force-with-lease=" + guard + ":" + head,
            "--force-with-lease=" + worker_ref + ":" + head, "origin",
            released_head + ":" + worker_ref, ":" + guard)
        print("YIELDED_ATOMIC_RESERVATION", worker, released_head, flush=True)
        raise SystemExit(3)
    print("VERIFIED_ATOMIC_RESERVATION", worker, head, guard, flush=True)
