"""Bounded independent physical propagation for a fixed native secondary prefix."""
import base64
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time
import zlib

EXPECTED = {"geometry.bin":"2f5722dcfb1c631ee53742ddaefdfe3353d1049ab3eefd1c89738e4a3921600a",
            "labels.bin":"00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981",
            "flags.bin":"02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede"}
ROOT_SHA = "69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e"
BRANCH = "research/math-fleet/w102"
INDEX = "fd1d88b63e4a5eaaee4baba547589dd0897f88db"
LOCAL = {4010,4009,3063,3809}
HERE = Path(__file__).resolve().parent
SCOPE = HERE.parent
GITROOT = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())

def checked(*args, cwd=None):
    return subprocess.run([str(x) for x in args],check=True,capture_output=True,text=True,cwd=cwd).stdout

def get(path):
    return json.loads(path.read_bytes())

def hash_file(path):
    with path.open("rb") as fp:
        return hashlib.file_digest(fp,"sha256").hexdigest()

def packed(result):
    data=json.dumps(result,sort_keys=True,separators=(",",":")).encode()
    return (json.dumps({"raw_sha256":hashlib.sha256(data).hexdigest(),
                        "json_zlib_base64":base64.b64encode(zlib.compress(data,9)).decode()},
                       separators=(",",":"))+"\n").encode()

def fetch_research_head():
    checked("git","fetch","--quiet","--no-tags","--depth=1","origin","refs/heads/"+BRANCH)
    return checked("git","rev-parse","FETCH_HEAD").strip()

def previous(head, relative):
    obj=subprocess.run(["git","show",head+":"+relative.as_posix()],capture_output=True)
    if obj.returncode:
        if b"does not exist in" in obj.stderr or b"exists on disk, but not in" in obj.stderr:return None
        raise RuntimeError(obj.stderr.decode(errors="replace"))
    raw=json.loads(obj.stdout);data=zlib.decompress(base64.b64decode(raw["json_zlib_base64"],validate=True))
    if hashlib.sha256(data).hexdigest()!=raw["raw_sha256"]:raise ValueError("invalid saved receipt")
    return json.loads(data)

def save(destination, obj, temp):
    relative=destination.relative_to(GITROOT)
    if destination.parent != HERE/"results" or obj["signed_secondary"] not in ACTIVE:
        raise ValueError("outside reserved destination")
    content=packed(obj)
    for retry in range(10):
        head=fetch_research_head();old=previous(head,relative)
        if old is not None:
            if old!=obj:raise ValueError("different receipt already committed at "+str(relative))
            return
        work=Path(temp)/"publisher"
        checked("git","worktree","add","--quiet","--detach","--no-checkout",work,head)
        try:
            # Populate only the index. The detached publisher contains this one new working file.
            checked("git","read-tree",head,cwd=work)
            target=work/relative;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(content)
            checked("git","add","--sparse","--",relative,cwd=work)
            changed=checked("git","diff","--cached","--name-only",head,cwd=work).splitlines()
            if changed!=[relative.as_posix()]:raise ValueError("unscoped change")
            checked("git","-c","user.name=W102 research","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
                    "commit","--quiet","-m",f"MO-460505 W102 physical native {destination.stem}",cwd=work)
            out=subprocess.run(["git","push","origin","HEAD:refs/heads/"+BRANCH],cwd=work,text=True,capture_output=True)
            if not out.returncode:
                print(json.dumps({"checkpoint":relative.as_posix(),"sha":checked("git","rev-parse","HEAD",cwd=work).strip()}),flush=True)
                return
            if "fetch first" not in out.stderr and "non-fast-forward" not in out.stderr and "cannot lock ref" not in out.stderr:raise RuntimeError(out.stderr)
        finally:
            checked("git","worktree","remove","--force",work)
        time.sleep(2+retry)
    raise RuntimeError("scoped CAS retries exhausted")

def write_table(path, rows):
    path.write_text("".join(" ".join(map(str,[r["support"],r["id"],*(z for cell in r["cells"] for z in cell)]))+"\n" for r in rows))

def state_file(prefix,suffix):return Path(str(prefix)+"-"+suffix+".bin")

def stages(start,tables,prefix,limit,target=None):
    table=Path(str(prefix)+"-fixed.txt");write_table(table,tables)
    prior=start;log=[]
    for step in range(limit):
        out=Path(str(prefix)+"-"+str(step))
        raw=checked(EXE,GEOM,state_file(prior,"keys"),state_file(prior,"flags"),table,out)
        stats=json.loads(raw);log.append(stats)
        if "contradiction" in stats:return None,log
        current=hash_file(state_file(out,"physical"));stats["physical_sha256"]=current
        if prior!=start:
            for ext in ("physical","keys","flags"):state_file(prior,ext).unlink()
        prior=out
        if current==target or not stats["merges"] and not stats["new_forced_labels"]:break
    if target and log[-1]["physical_sha256"]!=target:raise ValueError("historical physical ledger disagrees")
    return prior,log

def classify(prefix,fixed,rows,scratch):
    f=scratch/"fixed.txt";write_table(f,fixed)
    return json.loads(checked(SCORER,state_file(prefix,"physical"),f,rows))

def conditional_rows(r, initial, path):
    selected={}
    for i,n,b64 in r["compulsory_signed_domains"]:
        bits=base64.b64decode(b64,validate=True)
        keys={k for k in range(1,8*len(bits)+1) if bits[(k-1)//8]>>(k-1)%8&1}
        if len(keys)!=n:raise ValueError("incorrect signed domain")
        selected[i]=keys
    rows={k:v for k,v in initial.items() if k[0] in selected and k[1] in selected[k[0]]}
    if len(rows)!=sum(map(len,selected.values())):raise ValueError("missing native placement")
    write_table(path,rows.values());return rows

def run_case(id,root,initial,base,workspace):
    name=f"secondary-{id}"
    out=HERE/"results"
    final_path=out/(name+"-result.json")
    if previous(fetch_research_head(),final_path.relative_to(GITROOT)) is not None:return
    parent_key=MODEL[id]
    with tempfile.TemporaryDirectory(dir=workspace) as sub:
        work=Path(sub);r=get(SCOPE/f"native-76-secondary-{id}-projection.json")
        if r["condition"]!=[[27,10],[19,id]]:raise ValueError("wrong V8 parent")
        rows=conditional_rows(r,initial,work/"options.txt")
        fixed=[root,parent_key["model"]]
        parent,log=stages(base,fixed,work/"pair",4,parent_key["sha"])
        common={"specimen":323,"signed_secondary":id,"condition":[[27,10],[19,id]],"input_index":INDEX}
        if not parent:raise ValueError("earlier hashed secondary state now contradicts")
        scan=classify(parent,fixed,work/"options.txt",work)
        s,n,children=min(scan["domains"],key=lambda row:(len(row[2]),row[0]))
        pair={**common,"stage":"full conditional class and signed pencil projection","stages":log,"physical":scan,
              "smallest_support":s,"signed_children":children}
        save(out/(name+"-pair.json"),pair,workspace)
        if not children or len(children)>12:
            final={**common,"outcome":"empty mandatory support" if not children else "bounded unresolved",
                   "smallest_support":s,"signed_children":children,"pair_receipt":name+"-pair.json"}
            save(final_path,final,workspace);return
        thirds=[]
        for child in children:
            fthird=out/f"{name}-third-{s}-{child}.json";existing=previous(fetch_research_head(),fthird.relative_to(GITROOT))
            if existing:
                if existing["third"]!=[s,child]:raise ValueError("wrong saved third")
                thirds.append(existing["outcome"]);continue
            if time.monotonic()>DEADLINE:raise TimeoutError("budget reached after durable signed results")
            chosen=[*fixed,rows[s,child]]
            leaf,log3=stages(parent,chosen,work/f"child-{child}",3)
            result={**common,"third":[s,child],"stages":log3}
            if leaf is None:result["outcome"]="physical contradiction"
            else:
                data=classify(leaf,chosen,work/"options.txt",work)
                narrow=min(data["domains"],key=lambda row:(len(row[2]),row[0]))
                result.update(physical=data,smallest_support=narrow[0],signed_fourth_choices=narrow[2],
                              outcome="empty mandatory fourth support" if not narrow[2] else "bounded unresolved")
                for suffix in ("physical","keys","flags"):state_file(leaf,suffix).unlink()
            save(fthird,result,workspace);thirds.append(result["outcome"])
        final={**common,"outcome":"bounded unresolved" if "bounded unresolved" in thirds else "all third placements excluded",
               "smallest_support":s,"signed_children":children,"third_outcomes":thirds}
        save(final_path,final,workspace)

def main(manifest,workspace):
    global ACTIVE,EXE,SCORER,GEOM,MODEL,DEADLINE
    cfg=get(manifest);asset=get(SCOPE/"native-76-secondary-reservation.json")["signed_ids"]
    ACTIVE=set(cfg["signed_ids"])
    if not ACTIVE or len(ACTIVE)!=len(cfg["signed_ids"]) or not ACTIVE.issubset(set(asset)-LOCAL) or cfg["projection_index"]!=INDEX:
        raise ValueError("bad scoped request")
    if cfg.get("format")!=1 or cfg.get("mode") not in ("initial","resume"):
        raise ValueError("unknown request format")
    if cfg["mode"]=="initial":
        if manifest.name!="first-72.json" or cfg["signed_ids"]!=[x for x in asset if x not in LOCAL]:raise ValueError("altered first reservation")
    else:
        parent=cfg.get("previous_progress_commit","")
        if len(parent)!=40 or any(ch not in "0123456789abcdef" for ch in parent):raise ValueError("missing progress pin")
        checked("git","fetch","--quiet","--depth=1","origin",parent)
        changed=checked("git","show","--format=","--name-only",parent).splitlines()
        if not any(x.startswith((HERE/"results").relative_to(GITROOT).as_posix()+"/") for x in changed):
            raise ValueError("resume requires a substantive previous delivery")
    for relative, blob in cfg["scientific_file_blobs"].items():
        if checked("git","hash-object",GITROOT/relative).strip()!=blob:raise ValueError("scientific input blob mismatch: "+relative)
    checked("git","fetch","--quiet","--no-tags","--depth=1","origin",INDEX)
    for id in ACTIVE:
        file=SCOPE/f"native-76-secondary-{id}-projection.json"
        expected=checked("git","rev-parse",INDEX+":"+file.relative_to(GITROOT).as_posix()).strip()
        if expected!=checked("git","hash-object",file).strip():raise ValueError("changed fixed physical domain")
    resultdir=HERE/"results"
    current=fetch_research_head()
    remaining=[i for i in cfg["signed_ids"] if previous(current,(resultdir/f"secondary-{i}-result.json").relative_to(GITROOT)) is None]
    if not remaining:print("All requested physical checkpoints present");return
    DEADLINE=time.monotonic()+int(os.environ.get("W102_BUDGET_SECONDS","7800"))
    workspace.mkdir(parents=True,exist_ok=True)
    mat=workspace/"physical"
    checked("node",SCOPE.parents[2]/"short-domain"/"reconstruct-1996-incidence-input.mjs",mat)
    for f,dig in EXPECTED.items():
        if hash_file(mat/f)!=dig:raise ValueError("untrusted binary input "+f)
    GEOM=mat/"geometry.bin";base=workspace/"bare"
    for src,dst in [("labels.bin","keys"),("flags.bin","flags")]:os.link(mat/src,state_file(base,dst))
    EXE=workspace/"stage";SCORER=workspace/"native"
    for name,exe in [("native-pencil-join-stage.cpp",EXE),("native-domain-scoring.cpp",SCORER)]:
        checked("g++","-std=c++20","-O1","-g0",SCOPE/name,"-o",exe)
    root,=get(SCOPE/"three-conditional-native-domains.json")["prefixes"][0]["fixed"]
    rootstate,_=stages(base,[root],workspace/"root27",4,ROOT_SHA)
    if rootstate is None:raise ValueError("root physical contradiction")
    part=get(SCOPE/"native-27-10-signed-215-partition.json");MODEL={}
    for (lo,hi),_ in part["twenty_range_sources"]:
        for row in get(SCOPE/f"native-27-10-deep-19-{lo:03d}-{hi:03d}.json")["records"]:
            if row["support19"] in ACTIVE:MODEL[row["support19"]]={"model":row["model"],"sha":row["leaf"]["physical_sha256"]}
    if set(MODEL)!=ACTIVE:raise ValueError("missing secondary ledger")
    catalogue=runpy.run_path(str(SCOPE/"export-conditional-rows.py"))
    opts=workspace/"initial.txt";catalogue["main"](SCOPE/"native-short-equivalences-and-1996.json",SCOPE/"three-conditional-native-domains.json",str(SCOPE/"verify-native-equivalences.py"),opts)
    initial={}
    for line in opts.read_text().splitlines():
        s,i,*cells=map(int,line.split());initial[s,i]={"support":s,"id":i,"cells":list(zip(cells[::2],cells[1::2]))}
    for id in remaining:
        if time.monotonic()>DEADLINE:raise TimeoutError("budget reached after durable signed results")
        run_case(id,root,initial,rootstate,workspace)

if __name__=="__main__":main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
