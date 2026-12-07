"""Resume the W390 immutable PR-head path audit from the authenticated native partial."""
import argparse
from datetime import datetime, timedelta, timezone
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
import zipfile

RUN = 47660023141
ARTIFACT = 16007064698
SOURCE = "557677e8ade5d5133b7adaee9f4ccd711a1f8b20"
ARCHIVE = "850dbfb13d8ad9e79ec2afa80b4063dbe490f06cab3aeb23e53e0eaacebe1f46"
POS = "5340cab5edcc7912b0e2605c426536adf7966d24"
NEG = "2f2c4a5502cbd25aada872017c5c5df2e709dc1a"
BLOB = "f0a656fca1fac385d3a55379097b06f532c0a804"
PATH = "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.lean"
SHARED = "6c5581274b616b0f85610ffb1176ed9c9d9ae045"
STAGES = ("open_suffix", "open_all", "recent_merged", "open_updates", "final_updates")
FILES = {"controls.json", "partial-heads.jsonl.gz", "progress.jsonl"}

def require(cond, why):
    if not cond:
        raise ValueError(why)

def iso(value):
    require(isinstance(value, str) and value.endswith("Z"), "invalid UTC")
    return datetime.fromisoformat(value[:-1] + "+00:00")

def utc():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")

def oid(value):
    return isinstance(value, str) and len(value) == 40 and all(c in "0123456789abcdef" for c in value)

def load_shared(path):
    source = path.read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    require(actual == SHARED, "original GraphQL parser differs")
    spec = importlib.util.spec_from_file_location("w390_old_census", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    require(shared.PROOF == PATH, "proof path changed")
    return shared

def check_controls(v):
    pos, neg = v["positive_control"], v["negative_control"]
    require(v["proof_path"] == PATH, "control path")
    iso(v["started_utc"])
    require(pos["oid"] == POS and pos["candidate"]["oid"] == BLOB
            and pos["candidate"]["path"] == PATH, "positive control")
    require(neg["oid"] == NEG and "candidate" in neg and neg["candidate"] is None, "negative control")

def checked_row(row):
    require(isinstance(row, (list, tuple)) and len(row) == 7, "malformed path row")
    n, branch, base, head, state, updated, entry = row
    require(type(n) is int and n > 0 and isinstance(branch,str) and branch and
            oid(base) and oid(head) and state in ("OPEN","MERGED") and
            (entry is None or oid(entry)), "invalid path row")
    iso(updated)
    return (n,base,head)

class VersionCache(dict):
    def __init__(self, old=None):
        super().__init__(old or {})
        self.by_head={}
        for version,entry in self.items():
            self.bind_head(version[2],entry)
    def bind_head(self,head,entry):
        require(head not in self.by_head or self.by_head[head]==entry,"immutable commit entry disagrees")
        self.by_head[head]=entry

def add_rows(cache, rows):
    for row in rows:
        version = checked_row(row)
        require(version not in cache or cache[version] == row[-1], "immutable entry disagrees")
        cache.bind_head(version[2],row[-1])
        cache[version] = row[-1]

def validate_members(controls, progress, rows):
    check_controls(controls)
    require(progress, "missing progress")
    for i, p in enumerate(progress, 1):
        require(p["phase"] == "open" and p["page"] == i and p["rows"] == 100*i,
                "unexpected native checkpoint sequence")
        require(p["next"]["hasNextPage"] is True and isinstance(p["next"]["endCursor"], str)
                and p["next"]["endCursor"] and p["unresolved"] == 0, "bad native cursor")
        require(p["hit_count"] == sum(x[-1] is not None for x in rows[(i-1)*100:i*100])
                + (progress[i-2]["hit_count"] if i>1 else 0), "wrong native hit count")
        iso(p["utc"])
    last = progress[-1]
    require(last["rows"] <= len(rows) <= last["rows"]+100, "partial member/checkpoint mismatch")
    require(all(row[4] == "OPEN" for row in rows), "non-open native phase")
    cache = VersionCache()
    add_rows(cache, rows)
    return cache,last

def check_metadata(meta):
    require(meta["id"] == ARTIFACT and meta["workflow_run"]["id"] == RUN and
            meta["workflow_run"]["head_sha"] == SOURCE and
            meta["digest"] == "sha256:"+ARCHIVE, "wrong native artifact provenance")
def check_archive(raw, size, expected):
    require(len(raw)==size and hashlib.sha256(raw).hexdigest()==expected,"wrong native ZIP bytes")

def load_seed(archive, metadata):
    meta=json.loads(metadata.read_bytes())
    check_metadata(meta)
    check_archive(archive.read_bytes(),meta["size_in_bytes"],ARCHIVE)
    with zipfile.ZipFile(archive) as z:
        names=set(z.namelist())
        prefix="results/" if names=={"results/"+f for f in FILES} else ""
        require(names=={prefix+f for f in FILES} and len(z.infolist())==len(FILES),"unexpected native members")
        controls=json.loads(z.read(prefix+"controls.json"))
        progress=[json.loads(x) for x in z.read(prefix+"progress.jsonl").splitlines()]
        rows=[json.loads(x) for x in gzip.decompress(z.read(prefix+"partial-heads.jsonl.gz")).splitlines()]
    cache,last=validate_members(controls,progress,rows)
    require(last["rows"] >= 45000,"native logs reached at least 45000")
    summary={"artifact_id":ARTIFACT,"artifact_sha256":ARCHIVE,"native_run":RUN,"native_head":SOURCE,
             "controls":controls,"last_complete_page":last,"stored_rows":len(rows),
             "distinct_versions":len(cache),"distinct_heads":len({r[3] for r in rows}),
             "stored_hits":[r for r in rows if r[-1] is not None],
             "post_page_rows":len(rows)-last["rows"]}
    return cache,summary

def dump(path,value):
    tmp=path.with_suffix(path.suffix+".tmp")
    tmp.write_text(json.dumps(value,separators=(",",":"))+"\n",encoding="utf-8")
    tmp.replace(path)

def first_state(seed):
    return {"stage":"open_suffix","cursor":seed["last_complete_page"]["next"]["endCursor"],
            "page":0,"since":seed["controls"]["started_utc"],"update_floor":None}

def transient_execution_error(payload):
    """GitHub can report an execution failure with HTTP 200 and no data."""
    if not isinstance(payload, dict) or payload.get("data") is not None:
        return False
    errors = payload.get("errors")
    return isinstance(errors, list) and bool(errors) and all(
        isinstance(error, dict)
        and error.get("type") in (None, "INTERNAL")
        and isinstance(error.get("message"), str)
        and error["message"].startswith("Something went wrong while executing your query on ")
        for error in errors
    )

class OutOfTime(Exception):
    pass

class Remote:
    def __init__(self, shared, minutes):
        self.s=shared
        self.deadline=time.monotonic()+minutes*60
        self.resume_at=0.0
    def wait(self,secs):
        if secs>=self.deadline-time.monotonic():
            raise OutOfTime
        if secs>0:
            time.sleep(secs)
    def get(self,doc,args):
        self.wait(max(0,self.resume_at-time.time()))
        request=Request("https://api.github.com/graphql",data=json.dumps({"query":doc,"variables":args}).encode(),
                        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Content-Type":"application/json",
                                 "User-Agent":"W390-exact-version-resume"})
        for i in range(5):
            left=self.deadline-time.monotonic()
            if left<3:
                raise OutOfTime
            try:
                with urlopen(request,timeout=min(60,left)) as resp:
                    payload=json.load(resp)
            except HTTPError as exc:
                if exc.code not in (429,502,503,504) or i==4:
                    raise
                self.wait(max(float(exc.headers.get("Retry-After",0)),2**i))
                continue
            except (TimeoutError, URLError):
                if i==4:
                    raise
                self.wait(2**i)
                continue
            if i < 4 and transient_execution_error(payload):
                self.wait(2**i)
                continue
            data=self.s.response_data(payload,doc,args)
            rate=data["rateLimit"]
            if rate["remaining"]<25:
                self.resume_at=iso(rate["resetAt"]).timestamp()+2
            return data
        raise RuntimeError("query exhausted")
    def control(self):
        data=self.get(self.s.CONTROL,{"head":POS,"base":NEG,"path":PATH})
        check_controls({"started_utc":utc(),"proof_path":PATH,"positive_control":data["fork"]["object"],
                        "negative_control":data["upstream"]["object"]})
    def page(self,state,order,direction,cursor):
        return self.get(self.s.PAGE,dict(state=state,order=order,direction=direction,cursor=cursor,limit=100))["repository"]["pullRequests"]
    def lookup(self,heads):
        require(1<=len(heads)<=20 and len(set(heads))==len(heads),"bad lookup group")
        args={"path":PATH,**{"h"+str(i):h for i,h in enumerate(heads)}}
        data=self.get(self.s.batch_query(len(heads)),args)["repository"]
        found={}
        for i,h in enumerate(heads):
            obj=data["h"+str(i)]
            if obj is None:
                continue
            require(obj["oid"]==h and "candidate" in obj,"unbound immutable commit")
            e=obj["candidate"]
            require(e is None or (e["path"]==PATH and oid(e["oid"])),"bad tree entry")
            found[h]=e["oid"] if e else None
        return found

def resolve(nodes,cache,lookup):
    checked,missing,need=[],[],[]
    for p in nodes:
        v=(p["number"],p["baseRefOid"],p["headRefOid"])
        if not oid(v[1]) or not oid(v[2]):
            missing.append(list(v))
        elif v not in cache and v[2] not in cache.by_head:
            need.append(v[2])
    unique=list(dict.fromkeys(need))
    found={}
    for i in range(0,len(unique),20):
        found.update(lookup(unique[i:i+20]))
    for p in nodes:
        v=(p["number"],p["baseRefOid"],p["headRefOid"])
        if not oid(v[1]) or not oid(v[2]):
            continue
        if v not in cache and v[2] not in cache.by_head and v[2] not in found:
            missing.append(list(v))
            continue
        row=[v[0],p["baseRefName"],v[1],v[2],p["state"],p["updatedAt"],
             cache[v] if v in cache else (cache.by_head[v[2]] if v[2] in cache.by_head else found[v[2]])]
        checked_row(row)
        checked.append(row)
    return checked,missing,len(unique)

def scan_page(state,seed,remote,cache,now):
    stage=state["stage"]
    opened=stage!="recent_merged"
    created=stage in ("open_suffix","open_all")
    lower=(iso(seed["controls"]["started_utc"])-timedelta(days=1)) if not opened else iso(state["since"])
    result=remote.page("OPEN" if opened else "MERGED","CREATED_AT" if created else "UPDATED_AT",
                       "ASC" if created else "DESC",state["cursor"])
    rows=result["nodes"]
    require(isinstance(rows,list) and len(rows)<=100,"bad roster page")
    require(all(p["state"]==("OPEN" if opened else "MERGED") for p in rows),"wrong roster state")
    recent=[p for p in rows if created or iso(p["updatedAt"])>=lower]
    selected=recent if opened else [p for p in recent if p["mergedAt"] and iso(p["mergedAt"])>=lower]
    checked,missing,queries=resolve(selected,cache,remote.lookup)
    info=result["pageInfo"]
    require(isinstance(info["hasNextPage"],bool),"invalid pageInfo")
    more=info["hasNextPage"] and len(recent)==len(rows)
    nextstate=dict(state,page=state["page"]+1)
    if more:
        require(isinstance(info["endCursor"],str) and info["endCursor"] and
                info["endCursor"]!=state["cursor"],"stalled cursor")
        nextstate["cursor"]=info["endCursor"]
    else:
        ix=STAGES.index(stage)
        nextstate.update(stage=STAGES[ix+1] if ix+1<len(STAGES) else "complete",cursor=None,page=0)
        if nextstate["stage"]=="open_updates":
            nextstate["update_floor"]=now
        if nextstate["stage"]=="final_updates":
            require(state["update_floor"] is not None,"missing update watermark")
            nextstate["since"]=state["update_floor"]
    return {"from":state,"next":nextstate,"utc":now,"checked":checked,"unresolved":missing,
            "unresolved_meta":[[p["number"],p["baseRefName"],p["baseRefOid"],p["headRefOid"],p["state"],p["updatedAt"]]
                               for p in selected if (p["number"],p["baseRefOid"],p["headRefOid"]) in
                               {tuple(v) for v in missing}],
            "roster":len(rows),"selected":len(selected),"lookup_distinct_heads":queries}

def replay(directory,seed,original):
    cache=VersionCache(original)
    state=first_state(seed)
    hits,unresolved,counts={},set(),{}
    entries=sorted((directory/"pages").glob("*.json"))
    for i,path in enumerate(entries,1):
        require(path.name==f"{i:06d}.json","gap in local page history")
        record=json.loads(path.read_bytes())
        require(record["from"]==state,"local cursor/phase chain mismatch")
        nxt=record["next"]
        if "fresh_restore" in record:
            iso(record["fresh_restore"])
            require(nxt==dict(first_state(seed),stage="open_all",cursor=None) and
                    record["checked"]==[] and record["unresolved"]==[],"invalid fresh roster reset")
        elif nxt["stage"]==state["stage"]:
            require(nxt["page"]==state["page"]+1 and nxt["cursor"] and nxt["cursor"]!=state["cursor"],
                    "stalled journal progress")
        else:
            ix=STAGES.index(state["stage"])
            require(nxt["stage"]==(STAGES[ix+1] if ix+1<len(STAGES) else "complete") and
                    nxt["page"]==0 and nxt["cursor"] is None,"journal skips scan stage")
        require(record["selected"]==len(record["checked"])+len(record["unresolved"]),"incomplete journal page")
        state=nxt
        add_rows(cache,record["checked"])
        phase=record["from"]["stage"]
        counts[phase]=counts.get(phase,0)+len(record["checked"])
        for v in record["unresolved"]:
            unresolved.add(tuple(v))
        for r in record["checked"]:
            version=checked_row(r)
            unresolved.discard(version)
            if r[-1] is not None:
                hits[version]=r
    return cache,state,len(entries),hits,unresolved,counts

def retry_unresolved(out,cache,missing,hits,lookup):
    file=out/"retried.json"
    saved=json.loads(file.read_bytes()) if file.exists() else []
    pending=set(missing)
    for row in saved:
        ver=checked_row(row)
        require(ver in pending or (ver in cache and cache[ver]==row[-1]),"retry row not in unresolved history")
        missing.discard(ver)
        if row[-1] is not None:
            hits[ver]=row
    add_rows(cache,saved)
    if not missing:
        return
    meta={}
    for page in sorted((out/"pages").glob("*.json")):
        for r in json.loads(page.read_bytes()).get("unresolved_meta",[]):
            ver=(r[0],r[2],r[3])
            if ver in missing and oid(r[2]) and oid(r[3]):
                meta[ver]=r
    heads=list(dict.fromkeys(v[2] for v in meta))
    for i in range(0,len(heads),20):
        found=lookup(heads[i:i+20])
        for ver,row in meta.items():
            if ver[2] in found and ver in missing:
                bound=row+[found[ver[2]]]
                add_rows(cache,[bound])
                saved.append(bound)
                missing.discard(ver)
                if bound[-1] is not None:
                    hits[ver]=bound
        dump(file,saved)

def restore_journal(path, expected, out, seed):
    require(expected and hashlib.sha256(path.read_bytes()).hexdigest()==expected,
            "resume journal archive hash mismatch")
    require(not any((out/"pages").iterdir()),"restore requires an empty local journal")
    with zipfile.ZipFile(path) as z:
        names=z.namelist()
        require(len(names)==len(set(names)) and "seed.json" in names,"missing or duplicate journal members")
        require(json.loads(z.read("seed.json"))==seed,"journal belongs to a different native seed")
        for name in names:
            if name in ("seed.json","summary.json","pages/"):
                continue
            if name=="retried.json":
                (out/name).write_bytes(z.read(name))
                continue
            parts=name.split("/")
            require(len(parts)==2 and parts[0]=="pages" and len(parts[1])==11 and
                    parts[1][:6].isascii() and parts[1][:6].isdigit() and parts[1][6:]==".json",
                    "unrecognized journal entry")
            (out/"pages"/parts[1]).write_bytes(z.read(name))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("shared",type=Path)
    parser.add_argument("archive",type=Path)
    parser.add_argument("metadata",type=Path)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--minutes",type=float,default=0)
    parser.add_argument("--journal",type=Path)
    parser.add_argument("--journal-sha256")
    args=parser.parse_args()
    require(args.minutes>=0,"negative time budget")
    shared=load_shared(args.shared)
    original,seed=load_seed(args.archive,args.metadata)
    out=args.directory
    (out/"pages").mkdir(parents=True,exist_ok=True)
    require(bool(args.journal)==bool(args.journal_sha256),"journal and hash must be paired")
    if args.journal:
        restore_journal(args.journal,args.journal_sha256,out,seed)
    dump(out/"seed.json",seed)
    cache,state,index,hits,missing,counts=replay(out,seed,original)
    if args.journal:
        fresh=dict(first_state(seed),stage="open_all",cursor=None)
        record={"fresh_restore":utc(),"from":state,"next":fresh,"selected":0,"checked":[],"unresolved":[]}
        index+=1
        dump(out/"pages"/f"{index:06d}.json",record)
        state=fresh
    def status(why):
        complete=state["stage"]=="complete" and not missing
        archived={checked_row(row):row for row in seed["stored_hits"]}
        combined=archived | hits
        value={"status":"complete" if complete else "partial","reason":why,"seed":seed,
               "stage":state,"journal_pages":index,"checked_per_phase":counts,
               "distinct_cached_versions":len(cache),"unresolved":[list(t) for t in sorted(missing,key=str)],
               "observed_hits":list(hits.values()),"archived_hit_versions":len(archived),
               "fresh_hit_versions":len(hits),"combined_hit_versions":len(combined),"at":utc(),
               "scope":"Immutable versions observed in the archived suffix, fresh open roster, recent merged roster and open updates since original launch. Later head changes require a fresh check."}
        dump(out/"summary.json",value)
        print("W390_RESUME "+json.dumps({k:v for k,v in value.items() if k not in ("seed","unresolved","observed_hits")}|{
              "seed_rows":seed["stored_rows"],"seed_cursor":seed["last_complete_page"]["next"]["endCursor"],
              "hits":len(combined),"unresolved":len(missing)}),flush=True)
        return complete
    if args.minutes==0:
        status("native seed authenticated")
        return
    remote=Remote(shared,args.minutes)
    try:
        remote.control()
        while state["stage"]!="complete":
            rec=scan_page(state,seed,remote,cache,utc())
            index+=1
            add_rows(cache,rec["checked"])
            dump(out/"pages"/f"{index:06d}.json",rec)
            for v in rec["unresolved"]:
                missing.add(tuple(v))
            for row in rec["checked"]:
                v=checked_row(row)
                missing.discard(v)
                if row[-1] is not None:
                    hits[v]=row
            counts[state["stage"]]=counts.get(state["stage"],0)+len(rec["checked"])
            state=rec["next"]
            if index%100==0:
                status("checkpoint")
        retry_unresolved(out,cache,missing,hits,remote.lookup)
        status("rosters visited")
    except OutOfTime:
        status("bounded pass paused before deadline")
    except Exception:
        status("stopped on unverified response")
        raise

if __name__=="__main__":
    main()
