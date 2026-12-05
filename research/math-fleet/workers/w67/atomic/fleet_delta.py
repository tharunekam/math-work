"""Screen the immutable changes on fleet branches for evidence concerning one exact problem."""
from collections import Counter
from pathlib import PurePosixPath
import json
import re
from subprocess import TimeoutExpired
import unicodedata

PREFIX="research/math-fleet/"
WORKER=PREFIX+"w67"
BASE=PREFIX+"workers/w67/"
SUFFIXES={".json",".jsonl",".md",".txt"}
OWNERS={"worker","worker_id","owner","owner_id","worker_branch","branch","run_id","claimed_by"}
MATERIAL=OWNERS|{"status","state","phase","stage","lease","generation","expires_at","publish_intent",
                "submission","proof_path","checkpoint","problem_id","target","task","target_id","problem",
                "claim","claimed_at","renewed_at","heartbeat_at","acquired_at","operation","op"}
IDENTITY={"problem","problem_id","target","target_id","task","task_id","catalog_id","theorem","proof_path"}
PASSIVE=re.compile(r"\b(?:unclaimed|unowned|released|withdrawn|abandoned|available|candidate(?:s)?|screen(?:ed|ing)?|"
                   r"no (?:active )?(?:claim|owner|lease)|not (?:yet )?claimed|never claimed)\b",re.I)
POSITIVE=re.compile(r"\b(?:claim(?:ed|ing)?|owner(?:ship)?|lease(?:d)?|reserved|assigned|working on|"
                    r"in[ _-]progress|solv(?:ed|ing)|ready[ _-]for[ _-]publish|submitted|merged|accepted)\b",re.I)
ROLE=re.compile(r"(?:claim|lease|owner(?:ship)?|reserv(?:ation|ed)|handoff|(?:^|[/_.-])(?:state|status|control)(?:$|[/_.-]))",re.I)
PASSIVE_KEY=re.compile(r"candidate|screen|deconflict|audit|other_targets|unclaimed|available|related|catalog|priority",re.I)


def normalize(text):
    return "".join(c for c in unicodedata.normalize("NFKD",str(text)).casefold() if not unicodedata.combining(c))


class Exact:
    def __init__(self,target):
        if len(target)>180 or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*",target):
            raise ValueError("Unsupported catalogue ID spelling")
        exact_end=r"(?![A-Za-z0-9_]|[.-][A-Za-z0-9_]|[ /:_-]+(?i:variants?|parts?|subproblem)[ .:/_-])"
        self.canonical=re.compile(r"(?<![A-Za-z0-9_.-])"+re.escape(target)+r"(?:\.lean)?"+exact_end)
        forms=[]
        self.part=None
        self.root=None
        match=re.fullmatch(r"Erdos(\d+)\.erdos_\1(?:\.parts\.([ivxlcdm]+))?",target,re.I)
        if match:
            n=match[1];self.part=normalize(match[2]) if match[2] else None
            root=rf"erdos[ _#-]*{n}(?:\.erdos_{n})?"
            self.root=re.compile(root)
            if self.part:
                forms.append(rf"{root}(?:\.parts\.|[ _:/(-]+(?:part[s]?[ _.-]*)?){self.part}\)?")
            else:forms.append(root)
        # A punctuation full stop may end a sentence. An identifier segment starting
        # after a dot, underscore or hyphen belongs to a distinct catalogue task.
        boundary=r"(?![a-z0-9_]|[.-][a-z0-9_]|[ /:_-]+(?:variant[s]?|part[s]?|subproblem)[ .:/_-])"
        self.pattern=re.compile(r"(?<![a-z0-9_.-])(?:"+"|".join(forms)+r")(?:\.lean)?"+boundary) if forms else None
    def has(self,text):
        return self.canonical.search(str(text)) is not None or bool(self.pattern and self.pattern.search(normalize(text)))


def signatures(raw,path,ref,target,run):
    text=raw.decode("utf-8-sig")
    filekind=bool(ROLE.search(path));suffix=PurePosixPath(path).suffix.lower()
    path_target=target.has(str(PurePosixPath(path).with_suffix("")))
    own_ref=ref==WORKER
    claim_path=BASE+"runs/"+run+"/CLAIM.json"
    facts=Counter()
    def canonical(record):
        return json.dumps(record,sort_keys=True,ensure_ascii=False,separators=(",",":"))
    def owned(record,trail):
        if not own_ref or record.get("run_id")!=run:return False
        if any(k in record and record[k] not in ("w67",WORKER,run) for k in OWNERS-{"run_id"}):return False
        if path==BASE+"atomic/request.json" and not trail:
            return record.get("schema") in {"w67-atomic-request-v1","w67-atomic-request-v2"} and record.get("operation") in ("claim","heartbeat")
        return (record.get("worker")=="w67" or record.get("worker_branch")==WORKER) and (
            (path==claim_path and not trail) or (path==BASE+"STATE.json" and trail==("new_problem_claim",)))
    def prose(line,context=False):
        norm=" ".join(normalize(line).split())
        if target.has(line) and not PASSIVE.search(norm) and (context or POSITIVE.search(norm)):
            facts["text "+norm]+=1
    def visit(value,trail=(),authority=False,inherited=None):
        if isinstance(value,list):
            for entry in value:visit(entry,trail,authority,inherited)
            return
        if not isinstance(value,dict):
            if isinstance(value,str) and (not trail or not PASSIVE_KEY.search(str(trail[-1]))):
                prose(value,authority)
            return
        keys={str(k).lower():v for k,v in value.items()}
        status=normalize(keys.get("status",keys.get("phase",keys.get("state",""))))
        dormant=status in {"released","withdrawn","abandoned","unclaimed","available"}
        source=False
        for key,item in keys.items():
            if not isinstance(item,str) or (key not in IDENTITY and PASSIVE_KEY.search(key)):continue
            exact=target.has(item)
            if not exact and target.part and key in IDENTITY and target.root.fullmatch(normalize(item)):
                exact=normalize(keys.get("part","")).strip("() ")==target.part
            if exact and (key in IDENTITY or (not PASSIVE.search(item) and POSITIVE.search(item)) or
                          ((filekind or authority) and key in {"id","name","url","problem_url"})):
                source=True
        if inherited or (not trail and path_target and (filekind or set(keys)&MATERIAL)):source=True
        material={k:v for k,v in keys.items() if k in MATERIAL}
        material.update({k:keys[k] for k in IDENTITY if k in keys})
        if source and not dormant and not owned(keys,trail):
            # A URL of a candidate outside ownership context does not establish a claim.
            if authority or filekind or inherited or any(k in keys for k in OWNERS|{"status","phase","lease","claim"}):
                facts["record "+canonical([inherited,material])]+=1
            else:
                for k,v in keys.items():
                    if isinstance(v,str):prose(v)
        for key,item in value.items():
            subkey=str(key).lower()
            if owned(keys,trail) and subkey in {"foreground","clearance","claim_clearance","checked_fleet_heads",
                                               "last_request_commit","archive","expected","guard","evidence"}:
                # Clearance text describes other filings. Explicitly owned nested records are still screened.
                def nested(entry):
                    if isinstance(entry,dict):
                        if set(entry)&(OWNERS|{"claim","lease","new_problem_claim","problem_id"}):
                            visit(entry,trail+(key,),bool(ROLE.search(subkey)))
                        else:
                            for child in entry.values():nested(child)
                    elif isinstance(entry,list):
                        for child in entry:nested(child)
                nested(item)
                continue
            if PASSIVE_KEY.search(subkey) and not ROLE.search(subkey):
                continue
            if isinstance(item,(list,dict)):
                exact_key=target.has(key)
                visit(item,trail+(key,),bool(ROLE.search(subkey)) or (authority and not source),
                      str(key) if exact_key else None)
            elif isinstance(item,str) and not source and not dormant:
                if target.has(key) and not PASSIVE.search(item):
                    facts["key "+canonical([key,item])]+=1
                else:prose(item,authority and not PASSIVE_KEY.search(subkey))
    if suffix in (".json",".jsonl"):
        try:
            if suffix==".json":visit(json.loads(text))
            else:
                for line in text.splitlines():
                    if line.strip():visit(json.loads(line))
            return facts
        except (json.JSONDecodeError,UnicodeError):
            facts.clear()
    # Preserve the target line and only nearby ownership fields in free-form logs.
    lines=text.splitlines()
    for i,line in enumerate(lines):
        if not target.has(line) and not (path_target and POSITIVE.search(line)):continue
        if PASSIVE.search(line):continue
        fields=[]
        for j in range(i+1,min(i+8,len(lines))):
            candidate=lines[j].strip()
            if not candidate or candidate.startswith("#") or target.has(candidate):break
            if re.search(r"\b(?:target|problem(?:_id)?|task)\s*[:=]",candidate,re.I):break
            if re.match(r"[-*\s]*(?:worker|run[_ -]?id|owner|lease|expires|status|phase)\b\s*[:=]",candidate,re.I):
                fields.append(" ".join(normalize(candidate).split()))
        if any(PASSIVE.search(x) for x in fields):continue
        if filekind or POSITIVE.search(line) or fields:
            facts["line "+canonical([" ".join(normalize(line).split()),fields])]+=1
    return facts


def files(repo,before,after,git):
    if before is None:
        rows=git(repo,"ls-tree","-r","-z","--full-tree",after).stdout.split(b"\0")
        for entry in rows:
            if entry:
                meta,name=entry.split(b"\t",1);mode,kind,oid=meta.split()
                if kind==b"blob":yield name.decode(),None,oid.decode()
        return
    entries=git(repo,"diff-tree","-r","--no-commit-id","--raw","--no-abbrev","--no-renames","-z",before,after,"--").stdout.split(b"\0")
    for i in range(0,len(entries)-1,2):
        oldmode,newmode,old,new,_=entries[i][1:].split()
        if newmode not in (b"100644",b"100755",b"120000"):continue
        yield entries[i+1].decode(),old.decode() if oldmode in (b"100644",b"100755",b"120000") else None,new.decode()


def scan_fleet(repo,baseline,current,target,run_id,*,git,ensure):
    matcher=Exact(target);results=[];cache={}
    for ref,head in sorted(current.items()):
        if not ref.startswith(PREFIX) or baseline.get(ref)==head:continue
        before=baseline.get(ref,baseline.get(WORKER));point={"ref":ref,"from":before,"to":head}
        if before==head:continue
        try:
            ensure(repo,[v for v in (before,head) if v is not None])
            for path,old,new in files(repo,before,head,git):
                if PurePosixPath(path).suffix.lower() not in SUFFIXES:continue
                # Match fleet-audit ownership paths (including arbitrary log names under claims/leases).
                # Other files can qualify through their target-specific filename or the versioned request.
                if not (ROLE.search(path) or matcher.has(str(PurePosixPath(path).with_suffix("")))
                        or path==BASE+"atomic/request.json"):continue
                def inspect(oid):
                    if oid is None:return Counter()
                    # Cache immutable facts across refs; actual own-record exceptions apply only on W67.
                    key=(oid,path,ref==WORKER)
                    if key not in cache:
                        raw=git(repo,"cat-file","blob",oid).stdout
                        cache[key]=signatures(raw,path,ref,matcher,run_id)
                    return cache[key]
                try:
                    fresh=inspect(new)-inspect(old)
                    if fresh:
                        results.append({**point,"path":path,"reason":"New or materially changed exact-target ownership evidence",
                                        "old_blob":old,"new_blob":new})
                except (ValueError,RuntimeError,OSError,TimeoutExpired) as exc:
                    results.append({**point,"path":path,"reason":"Could not determine exact-target ownership: "+str(exc)[:220]})
        except (ValueError,RuntimeError,OSError,TimeoutExpired) as exc:
            results.append({**point,"reason":"Could not inspect changed worker trees: "+str(exc)[:220]})
    return results
