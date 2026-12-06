"""Resume the forty disjoint physical frontiers of specimen 323 with point 21 exterior."""
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time

BRANCH = "research/math-fleet/w102"
STUDY = Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39")
AREA = STUDY / "ambient-no21"
ROOT_PIN = "1e8017b4f3ed89a501f543e4ab60be47604b9c8b"
PHYSICAL_PIN = "a7f00b24b872fbf3b874591222778f27743a0297"
PILOT_PIN = "15c6749a7f29cedd6965e317bef160194f305400"
SOLVER_PIN = "65e1761883032b7ceb904ed7e35596e3c403a1cb"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git(*args, cwd=None, check=True):
    return subprocess.run(["git",*args],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=check)

def tip():
    git("fetch","--quiet","--depth=1","origin","refs/heads/"+BRANCH)
    return git("rev-parse","FETCH_HEAD").stdout.decode().strip()

def file_at(commit,path):
    q=git("show",commit+":"+path.as_posix(),check=False)
    if q.returncode==0:
        return q.stdout
    if b"does not exist" in q.stderr or b"exists on disk" in q.stderr:
        return None
    raise RuntimeError(q.stderr.decode())


def append(path,raw,target,wave):
    for attempt in range(21):
        baseline=tip()
        old=file_at(baseline,path)
        if old is not None:
            if old!=raw: raise RuntimeError("immutable range collision "+str(path))
            return
        with tempfile.TemporaryDirectory() as td:
            repo=Path(td)/"publish"
            git("worktree","add","--quiet","--detach",str(repo),baseline)
            try:
                target=repo/path
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(raw)
                git("add","--",path.as_posix(),cwd=repo)
                assert git("diff","--cached","--name-only",cwd=repo).stdout.decode().splitlines()==[path.as_posix()]
                git("-c","user.name=W102 ambient P1 search","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-qm",f"mo-460505 W102 advance ambient D41=1170 D1380={target} to DFS wave {wave}",cwd=repo)
                pushed=git("push","origin","HEAD:refs/heads/"+BRANCH,cwd=repo,check=False)
                if not pushed.returncode: return
                if not any(key in pushed.stderr for key in (b"fetch first",b"non-fast-forward",b"cannot lock ref",b"failed to update ref",b"expected")):
                    raise RuntimeError(pushed.stderr.decode())
            finally:
                git("worktree","remove","--force",str(repo))
        time.sleep(min(attempt+1,9)+random.random())
    raise RuntimeError("could not commit a verified range after 21 leases")


def checked_blob(commit, path):
    subprocess.run(["git","fetch","--quiet","--depth=1","origin",commit],check=True)
    raw=file_at(commit,path)
    if raw is None or path.read_bytes()!=raw:
        raise ValueError(f"Changed scientific input {path} from {commit}")
    return raw

def finished_case(q):
    return not q["pending"] or any(n.get("end")=="complete-internal-pair-table"
                                   or isinstance(n.get("end"),list) and n["end"][:1]==["complete-internal-pair-table"]
                                   for n in q["nodes"])

def validate(raw,t,wave,prev_hash,previous,budget):
    q=json.loads(raw)
    assert q["condition"]=="21 outside canonical P1" and q["absolute_signed_cells"]==638103
    assert q["root"]==[[41,1170],[1380,t]] and q["wave"]==wave
    assert q["conditional_physical"] is True and q["previous_sha256"]==prev_hash and q["initial_pending"]==previous
    stack=list(previous)
    nodes=q["nodes"]
    assert 1<=len(nodes)<=budget
    for n in nodes:
        path=stack.pop()
        assert path==n["path"] and isinstance(n["size"],int) and n["size"]>=0
        if "options" in n:
            assert "end" not in n and isinstance(n["axis"],int)
            options=n["options"]
            assert options==sorted(set(options)) and all(type(x)==int and 0<=x<2187 for x in options)
            stack.extend(path+[[n["axis"],x]] for x in reversed(options))
        else:
            assert n["end"]
    assert stack==q["pending"] and (len(nodes)==budget or not stack)
    return q

def main():
    if os.environ.get("GITHUB_REPOSITORY")!="tharunekam/math-work" or os.environ.get("GITHUB_REF")!="refs/heads/"+BRANCH:
        raise ValueError("Wrong repository or branch")
    lane=int(sys.argv[1])
    work=Path(sys.argv[2]).resolve()
    assert 0<=lane<4
    changed=git("diff-tree","--no-commit-id","--name-only","-r","HEAD^","HEAD").stdout.decode().splitlines()
    if len(changed)!=1 or not re.fullmatch(re.escape(str(AREA))+r"/requests/[a-z0-9-]+\.json",changed[0]):
        raise ValueError("A scientifically scoped, single newly added request is required")
    request_path=Path(changed[0])
    assert file_at("HEAD^",request_path) is None
    request=json.loads(request_path.read_bytes())
    assert request["solver_pin"]==SOLVER_PIN and request["physical_pin"]==PHYSICAL_PIN and request["root_pin"]==ROOT_PIN
    assert request["pilot_pin"]==PILOT_PIN and request["specimen"]==323 and request["budget"]==256
    target_wave=request["through_wave"]
    assert type(target_wave)==int and 1<=target_wave<=512
    driver=checked_blob(SOLVER_PIN,AREA/"continue.mjs")
    assert sha(driver)==request["solver_sha256"]
    sources=request["import_sha256"]
    assert len(sources)==17 and str(AREA/"continue.mjs") in sources
    for name,digest in sources.items():
        path=Path(name)
        assert path.is_relative_to(STUDY.parents[1]) and ".." not in path.parts and path.suffix==".mjs"
        current=path.read_bytes()
        assert sha(current)==digest and file_at(SOLVER_PIN,path)==current, f"Unpinned geometry source {name}"
    root=json.loads(checked_blob(ROOT_PIN,AREA/"d41-1170-full-second-pencil.json"))
    refinement=json.loads(checked_blob(PHYSICAL_PIN,AREA/"d41-1170-physical-refinement.json"))
    pilot=checked_blob(PILOT_PIN,AREA/"d41-1170-d1380-1267-pilot.json")
    ids=refinement["remaining_roots"]
    assert len(ids)==len(set(ids))==40 and ids==sorted(ids) and ids==request["root_ids"]
    states={}
    for idx,t in enumerate(ids):
        if idx%4!=lane: continue
        n=next(n for n in root["children"] if n["path"]==[[41,1170],[1380,t]])
        initial=[n["path"]+[[n["axis"],x]] for x in reversed(n["options"])]
        if t==1267:
            q=json.loads(pilot)
            assert q["initial_pending"]==initial and len(q["nodes"])==1024 and q["wave"]==1 and not finished_case(q)
            states[t]=(1,pilot,q["pending"],False)
        else:
            states[t]=(0,None,initial,False)
    budget=request["budget"]
    for wave in range(1,target_wave+1):
        existing_tip=tip()
        for t,(prior,prev,initial,done) in list(states.items()):
            if done or wave<=prior: continue
            assert wave==prior+1 and initial
            path=AREA/"checkpoints"/f"t{t:04d}"/f"w{wave:04d}.json"
            existing=file_at(existing_tip,path)
            prev_hash=sha(prev) if prev is not None else None
            if existing is None:
                if prev is not None:
                    (work/"previous.json").write_bytes(prev)
                out=work/"packet.json"
                subprocess.run(["node",str(AREA/"continue.mjs"),str(STUDY),str(work/"forbidden.bin"),str(t),
                                str(work/"previous.json") if prev is not None else "-",str(budget),str(out)],
                               check=True,timeout=810)
                raw=out.read_bytes()
            else:
                raw=existing
            q=validate(raw,t,wave,prev_hash,initial,budget)
            if existing is None: append(path,raw,t,wave)
            terminal=finished_case(q)
            states[t]=(wave,raw,q["pending"],terminal)
            print(json.dumps({"t":t,"wave":wave,"nodes":len(q["nodes"]),"pending":len(q["pending"]),
                              "internal_tables":sum(n.get("end")=="complete-internal-pair-table" for n in q["nodes"]),
                              "sha256":sha(raw),"published":existing is None}),flush=True)

if __name__=="__main__": main()
