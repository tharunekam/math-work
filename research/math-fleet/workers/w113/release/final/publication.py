"""Publish one hash-bound W113 batch against a compatible live upstream main."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen

FORK="tharunekam/open-math-agents"
UPSTREAM="lefttosolve2/open-math-agents"
OWNER="tharunekam"
CHECKER_INPUTS=("tools/check.sh","tools/lint.py","tools/oma_stage.lean","tools/oma_audit.lean","tools/proof_checkout.py")
ANCESTORS=("Erdos128.erdos_128.R2","Erdos128.erdos_128.R2.H2.R2","Erdos128.erdos_128.R2.H2.R2.H2.R1","Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1")

def git(cwd,*args,data=None,env=None,check=True):
    completed=subprocess.run(["git","-C",str(cwd),*map(str,args)],input=data,capture_output=True,env=env,timeout=900)
    if check and completed.returncode:
        raise RuntimeError("Git "+str(args[0])+" failed with exit "+str(completed.returncode))
    return completed

def external(env,path):
    p=subprocess.run(["gh","api","repos/"+path],env=env,capture_output=True,timeout=90)
    if p.returncode:
        raise RuntimeError("GitHub could not confirm "+path.split("?")[0])
    return json.loads(p.stdout)

def opened(env,branch):
    url=UPSTREAM+"/pulls?"+urlencode({"state":"all","base":"main","head":OWNER+":"+branch})
    rows=external(env,url)
    if not isinstance(rows,list):
        raise RuntimeError("GitHub did not return the pull request list")
    return next((item for item in rows if item["head"]["ref"]==branch and
                 item["head"]["repo"] and item["head"]["repo"]["full_name"].lower()==FORK),None)

def observed(status,pr):
    stage="MERGED" if pr.get("merged_at") else "SUBMITTED" if pr["state"]=="open" else "CLOSED"
    return dict(status,status=stage,url=pr["html_url"])

def earlier(paths):
    covered={}
    for start in range(0,len(paths),15):
        group=paths[start:start+15]
        # The single-PR endpoint always excludes its required 'by' handle. Two
        # distinct excluded handles recover both our other branches and competitors.
        for api,excluded in (("pending",OWNER),("pending",UPSTREAM.split("/")[0]),("queue",None)):
            q=urlencode({"view":"earliest","paths":",".join(group),**({"by":excluded} if excluded else {})})
            req=Request("https://lefttosolve.com/api/"+api+"?"+q,headers={"User-Agent":"W113-math-publisher/1"})
            with urlopen(req,timeout=25) as reply:
                record=json.load(reply)
            matches=record.get("earliest")
            if not isinstance(matches,dict):
                if api=="queue" and record.get("live") is False:
                    continue
                raise RuntimeError("Site returned no exact priority map")
            for key,row in matches.items():
                found=[p for p in group if p==key or Path(p).stem.lower()==key.lower()]
                if not found:
                    raise RuntimeError("Unknown target in site priority map")
                for p in found:
                    previous=covered.get(p)
                    if previous and previous["source"]==api=="pending":
                        if previous["record"]["pr"]<=row["pr"]:continue
                    covered[p]={"source":api,"record":row}
    return covered

def tree_entries(repo,rev,paths,env):
    if not paths: return {}
    out=git(repo,"ls-tree","-r","-z",rev,"--",*sorted(paths),env=env).stdout
    result={}
    for row in out.split(b"\0"):
        if row:
            info,path=row.split(b"\t",1)
            result[path.decode()]=info.split()[2].decode()
    return result

def checkout_compatible(repo,checked,live,env):
    if checked==live: return True
    paths=[*CHECKER_INPUTS,*("reductions/"+x+".lean" for x in ANCESTORS)]
    a=tree_entries(repo,checked,paths,env);b=tree_entries(repo,live,paths,env)
    if set(a)!=set(paths) or a!=b: return False
    def catalog(rev):
        doc=json.loads(git(repo,"show",rev+":data/catalog.json",env=env).stdout)
        entries=[x for x in doc["problems"] if x["id"]=="Erdos128.erdos_128"]
        if len(entries)!=1: raise RuntimeError("Unexpected Erdős128 catalogue")
        return doc["meta"]["upstreamCommit"],entries[0]
    return catalog(checked)==catalog(live)

def oid(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()

def make_ready_branch(repo,env,base,branch,title,raw_by_path):
    ref="refs/heads/"+branch
    reading=git(repo,"ls-remote","submission",ref,env=env).stdout.decode().split()
    previous=reading[0] if reading else None
    if previous:
        git(repo,"fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","submission",ref,env=env)
        if git(repo,"rev-parse","FETCH_HEAD",env=env).stdout.decode().strip()!=previous:
            raise RuntimeError("Submission branch advanced during reconciliation")
        parents=[l[7:] for l in git(repo,"cat-file","-p",previous,env=env).stdout.decode().splitlines() if l.startswith("parent ")]
        if not parents: raise RuntimeError("Existing submission has no upstream parent")
        anchor=parents[-1]
        git(repo,"fetch","--quiet","--depth=1","--filter=blob:none","--no-tags","origin",anchor,env=env)
        changed=git(repo,"diff","--name-only",anchor,previous,env=env).stdout.decode().splitlines()
        prior=tree_entries(repo,previous,changed,env)
        if any(p not in raw_by_path or prior.get(p)!=oid(raw_by_path[p]) for p in changed):
            raise RuntimeError("Existing fork branch contains other changes")
    git(repo,"read-tree",base,env=env)
    canonical=tree_entries(repo,base,raw_by_path,env)
    missing=[]
    for path,raw in sorted(raw_by_path.items()):
        blob=git(repo,"hash-object","-w","--stdin",data=raw,env=env).stdout.decode().strip()
        if path in canonical:
            if canonical[path]!=blob: raise RuntimeError("An upstream file already occupies "+path)
            continue
        missing.append(path)
        git(repo,"update-index","--add","--cacheinfo",f"100644,{blob},{path}",env=env)
    staged=git(repo,"write-tree",env=env).stdout.decode().strip()
    if sorted(git(repo,"diff","--name-only",base,staged,env=env).stdout.decode().splitlines())!=missing:
        raise RuntimeError("Fork delta differs from the checked subset")
    if not missing: return None,[]
    if previous and git(repo,"rev-parse",previous+"^{tree}",env=env).stdout.decode().strip()==staged:
        return previous,missing
    parents=["-p",base] if not previous else ["-p",previous,"-p",base]
    commit=git(repo,"commit-tree",staged,*parents,data=(title+"\n").encode(),env=env).stdout.decode().strip()
    git(repo,"push","--quiet","submission",commit+":"+ref,env=env,check=False)
    confirmed=git(repo,"ls-remote","submission",ref,env=env).stdout.decode().split()
    if not confirmed or confirmed[0]!=commit: raise RuntimeError("The fork did not confirm the checked branch")
    return commit,missing

def submit(m,src,title,body,branch):
    checked=m["upstream"]
    status={"status":"READY_FOR_PUBLISH","fork":FORK,"upstream":UPSTREAM,"checked_base":checked,"branch":branch}
    token=os.environ.get("W113_PUBLISH_TOKEN") or os.environ.get("GH_TOKEN")
    env=dict(os.environ,GIT_TERMINAL_PROMPT="0",GIT_CONFIG_COUNT="1")
    if token:
        env.update(GH_TOKEN=token,GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                   GIT_CONFIG_VALUE_0="AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+token).encode()).decode())
    else:
        if subprocess.run(["gh","auth","status","--hostname","github.com"],capture_output=True,timeout=30).returncode:
            return dict(status,detail="A fork-capable publisher credential is required.")
        env.update(GIT_CONFIG_KEY_0="credential.https://github.com.helper",GIT_CONFIG_VALUE_0="!gh auth git-credential")
    prior=opened(env,branch)
    if prior and prior["state"]=="open": return observed(status,prior)
    base=external(env,UPSTREAM+"/git/ref/heads/main")["object"]["sha"]
    status["base"]=base
    if not 1<=len(m["files"])<=200:
        raise ValueError("upstream batch file count")
    raw={}
    for path,want in m["files"].items():
        data=(Path(src)/path).read_bytes()
        if hashlib.sha256(data).hexdigest()!=want: raise ValueError("changed source "+path)
        raw[path]=data
    with tempfile.TemporaryDirectory() as temp:
        repo=Path(temp)
        git(repo,"init","--quiet");git(repo,"remote","add","origin","https://github.com/"+UPSTREAM+".git")
        git(repo,"remote","add","submission","https://github.com/"+FORK+".git")
        git(repo,"config","user.name","tharunekam");git(repo,"config","user.email","tharunekam@users.noreply.github.com")
        git(repo,"fetch","--no-tags","--quiet","--depth=1","--filter=blob:none","origin",*sorted({base,checked}),env=env)
        if not checkout_compatible(repo,checked,base,env):
            return dict(status,detail="The current checker, prerequisites or theorem catalogue changed; rerun the original check.")
        requirements=m["required_blobs"];seen=tree_entries(repo,base,requirements,env)
        waiting=[p for p,v in requirements.items() if seen.get(p)!=v]
        if waiting: return dict(status,status="WAITING_FOR_PREREQUISITES",waiting=waiting)
        known=tree_entries(repo,base,raw,env)
        if any(known[p]!=oid(raw[p]) for p in known):
            return dict(status,detail="An upstream target already contains different source.")
        missing=sorted(set(raw)-set(known))
        if not missing:
            return dict(status,status="MERGED" if prior and prior.get("merged_at") else "ALREADY_UPSTREAM",
                        **({"url":prior["html_url"]} if prior else {}))
        if prior:
            # A batch merger can close a PR with only some of its files on main.
            if len(missing)==len(raw):
                return dict(status,status="CLOSED_REVIEW",url=prior["html_url"],missing=missing)
            branch=branch+"-remaining-"+hashlib.sha256("\\n".join(missing).encode()).hexdigest()[:10]
            status["branch"]=branch
            restricted={p:raw[p] for p in missing}
            known_recovery=opened(env,branch)
            if known_recovery:
                if known_recovery["state"]=="open": return observed(status,known_recovery)
                return dict(status,status="CLOSED_REVIEW",url=known_recovery["html_url"],missing=missing)
            raw=restricted
        if not external(env,FORK).get("permissions",{}).get("push"):
            return dict(status,detail="The authenticated publisher lacks fork write access.")
        occupied=earlier(missing)
        if occupied: return dict(status,detail="A target already has a filing.",existing_filings=occupied)
        commit,missing=make_ready_branch(repo,env,base,branch,title,raw)
        if not missing: return dict(status,status="ALREADY_UPSTREAM")
        status["fork_commit"]=commit
        for attempt in range(2):
            prior=opened(env,branch)
            if prior: return observed(status,prior)
            if earlier(missing): return dict(status,detail="A new filing now covers this group.")
            try:
                p=subprocess.run(["gh","pr","create","--repo",UPSTREAM,"--base","main","--head",OWNER+":"+branch,
                    "--title",title,"--body-file",str(Path(body).resolve())],cwd=repo,env=env,capture_output=True,timeout=120)
            except subprocess.TimeoutExpired:
                # opened raises if the GitHub lookup is unavailable, so an ambiguous result cannot trigger a retry.
                prior=opened(env,branch)
                if prior: return observed(status,prior)
                if attempt==0: continue
                return dict(status,detail="The fork is confirmed; no upstream PR was visible after the second timeout.")
            if p.returncode==0 and p.stdout.decode().strip().startswith("https://github.com/"+UPSTREAM+"/pull/"):
                return dict(status,status="SUBMITTED",url=p.stdout.decode().strip())
            prior=opened(env,branch)
            if prior: return observed(status,prior)
            if b"502" not in p.stderr and b"timeout" not in p.stderr.lower(): break
            time.sleep(5)
        return dict(status,detail="Fork commit confirmed; upstream did not create a PR.")

ROOT_PARENT="reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.lean"
ROOT_PARENT_BLOB="053241fe29e533a5514c7462bfdb8b9093c7a82e"

def bind_requirements(part,files,src):
    required={}
    for path in part["requires_paths"]:
        if path==ROOT_PARENT:
            required[path]=ROOT_PARENT_BLOB
            continue
        raw=(Path(src)/path).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=files[path]:
            raise ValueError("prerequisite source mismatch: "+path)
        required[path]=oid(raw)
    return required
