"""Grade the capped eleven-site theorem on the original canonical statement and stock Lean.

Stages consume immutable native results for independently graded components.
Every reused object must have an unchanged source and an authenticated checker
receipt for its object and complete checked output.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
from pathlib import Path
import json,os,re,shutil,subprocess,sys,time,zipfile

project,work,receipt,canonical=map(lambda p:Path(p).resolve(),sys.argv[1:5])
stage=sys.argv[5];shard=int(sys.argv[6]) if len(sys.argv)>6 else 0
assert stage in {"basis","root","final","uncapped_chart","uncapped_full","compact_chart","compact_full"} and 0<=shard<3
packet=Path(__file__).resolve().parent
run=packet.parents[1];name_repo="tharunekam/math-work"
for d in (work,receipt,receipt/"objects",receipt/"logs"):d.mkdir(exist_ok=True,parents=True)
def sh(body):return sha256(body).hexdigest()
def blob(body):return sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()
def git(cwd,*argv,text=True):
    return subprocess.check_output(["git","-C",str(cwd),*argv],text=text)
def committed(path):
    oid=git(path.parent,"rev-parse","HEAD:./"+path.name).strip()
    raw=git(path.parent,"cat-file","blob",oid,text=False)
    assert blob(raw)==oid
    return raw
def save(path,data):path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf8")
formal=git(project,"rev-parse","HEAD").strip()
mathlib=git(project/".lake/packages/mathlib","rev-parse","HEAD").strip()
head=git(packet,"rev-parse","HEAD").strip()
version=subprocess.check_output(["lean","--version"],text=True).strip()
compiler="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
assert formal=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and mathlib=="0df444a360eaa60ab8c11dca51a86af692955474"
assert compiler in version and "4.33.1" in version
assert sh(canonical.read_bytes())=="706edf947ac8e101fd9ff395b153d3a2067dc4ea285118fbc0b5e8cb84254585"
fixed=work/"OMAStatements";fixed.mkdir(exist_ok=True)
with zipfile.ZipFile(canonical) as z:
    for f in z.namelist():
        leaf=Path(f).name
        if "/canonical-object/" in "/"+f and leaf.startswith("S_erdos_132."):
            (fixed/leaf).write_bytes(z.read(f))
upstream=blob((fixed/"S_erdos_132.lean").read_bytes())
assert upstream=="dbd51d6176978b2a6a89be618e5deb0843295f57"
assert sh((fixed/"S_erdos_132.olean").read_bytes())=="4fa760fc73cd06526adfc2413e99a54fb118d65573103aa8f4b50ffa314e48dc"

import importlib.util
unrestricted=stage.startswith(("uncapped_","compact_"))
render_script="render-uncapped-physical-endpoint.py" if unrestricted else "render-capped-eleven.py"
if stage.startswith("compact_"):render_script="render-compact-twelve-endpoint.py"
spec=importlib.util.spec_from_file_location("eleven_render",packet/render_script)
renderer=importlib.util.module_from_spec(spec);spec.loader.exec_module(renderer)
deps,source,generated=renderer.render(packet,work,receipt,unrestricted=True) if unrestricted else renderer.render(packet,work,receipt)
allmods=set(deps)
if stage=="compact_chart":targets=["TwelveCompactCounts","CompactCloudEdges","TwelveCompactWalk","CompactPhysicalR08Complete","CompactRarityR08Closed"]
elif stage=="compact_full":targets=["TwelveCompactCanonical"]
elif stage=="uncapped_chart":targets=["UncappedSparseSixCanonical","UncappedElevenResolveAnchors","UncappedCompleteSixR108"]
elif stage=="uncapped_full":targets=["UncappedElevenCanonical"]
elif stage=="final":targets=["CappedElevenRigidity"]
elif stage=="basis":
    targets=["NoSparseSevenPhysical","NoSparseSixPhysical","CanonicalElevenRegular","DirectPhysicalAllNeg","SevenDirectPhysicalNeg"]
    targets+=sorted(n for n in allmods if re.fullmatch(r"SixPinDenied(?:Lower|Upper|Direct)\d+|SevenExtraDeny(?:Lower|Upper)\d+",n))
else:
    targets=[]
    for n in allmods:
        m=re.fullmatch(r"(?:DirectRegistered|SevenRegistered)(\d+)",n)
        t=re.fullmatch(r"(?:DirectStep[456]R|SevenNormR)(\d+)(?:Normal|Physical)",n)
        if (m or t) and int((m or t).group(1))%3==shard:targets.append(n)
assert targets
need=set()
def want(n):
    if n in need:return
    need.add(n)
    for d in deps[n]:want(d)
for t in targets:want(t)
summary={"worker_commit":head,"lean":version,"formal":formal,"mathlib":mathlib,"canonical":upstream,
         "stage":stage,"shard":shard,"targets":targets,"closure":len(need),"artifacts":{},"modules":{}}
save(receipt/"source-closure.json",{n:{"blob":source[n],"imports":deps[n],"generated":generated[n]} for n in sorted(need)})
accepted={};candidates={};done_artifacts=set();status={}
# Some separate finite checkers need only the stock Lean distribution. Their
# receipts consequently have no project or Mathlib revision. Reuse one only
# when every external import in its actual source closure belongs to Lean.
from functools import lru_cache
@lru_cache(None)
def stock_closure(n):
    raw=(work/(n+".lean")).read_text(encoding="utf8")
    lines=re.findall(r"^(?:(?:public|private|meta) )*import (.+)$",raw,re.M)
    for line in lines:
        for module in line.split("--",1)[0].split():
            if module not in deps[n] and module.split(".")[0] not in {"Init","Std","Lean"}:
                return False
    return all(stock_closure(d) for d in deps[n])

axiom_re=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.M)
allowed={"propext","Classical.choice","Quot.sound"}
def parsed_axes(stdout):
    return {n:[a.strip() for a in axes.split(",") if a.strip()] for n,axes in axiom_re.findall(stdout)}
def grade_log(n,raw,log):
    text=log.decode("utf8",errors="replace").replace("\r\n","\n")
    want={line.split()[2] for line in raw.decode().splitlines() if line.startswith("#print axioms ")}
    audit=parsed_axes(text)
    assert all(any(v==q or v.endswith("."+q) for v in audit) for q in want) and all(set(a)<=allowed for a in audit.values()),(n,want-set(audit),audit)
    assert "sorryAx" not in text and "declaration uses" not in text,n
    if (unrestricted and n.startswith("Uncapped")) or n in {"NoSparseSevenPhysical","NoSparseSixPhysical","CappedElevenRigidity"}:assert "warning:" not in text,n
    return audit
def api(url):
    out=subprocess.run(["gh","api","repos/"+name_repo+"/"+url],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if out.returncode:raise RuntimeError(out.stderr.decode(errors="replace")[-1000:])
    return json.loads(out.stdout)
donors=json.loads(committed(packet/"capped-eleven-native-donors.json"))
if unrestricted:
    donors.update(json.loads(committed(packet/"uncapped-eleven-donors.json")))
    if stage.startswith("compact_"):
        donors.update(json.loads(committed(packet/"twelve-site-native-donors.json")))
same_run=int(os.environ.get("GITHUB_RUN_ID","0"))
def refresh():
    requested={int(k):v for k,v in donors.items()}
    if same_run:requested[same_run]=head
    for rid,commit in requested.items():
        try:
            meta=api("actions/runs/"+str(rid));assert meta["head_sha"]==commit
            status[rid]=meta["status"]
            listing=api(f"actions/runs/{rid}/artifacts?per_page=100")["artifacts"]
        except Exception as err:
            print("Donor metadata unavailable",rid,str(err),flush=True);continue
        for entry in listing:
            aid=entry["id"]
            if entry.get("expired") or aid in done_artifacts:continue
            done_artifacts.add(aid)
            if rid==same_run and not entry["name"].startswith(("w50-capped-eleven-","w50-uncapped-eleven-","w50-compact-twelve-")):continue
            # A native receipt, its original sources, a specific object, and the
            # actual command output must all be present in the same download.
            tmp=work/(f"artifact-{aid}.zip")
            try:
                with tmp.open("wb") as out:
                    subprocess.run(["gh","api",f"repos/{name_repo}/actions/artifacts/{aid}/zip"],stdout=out,check=True)
                digest=sh(tmp.read_bytes())
                assert entry["digest"]=="sha256:"+digest
                found={}
                with zipfile.ZipFile(tmp) as z:
                    names=set(z.namelist())
                    by_leaf={}
                    for name in names:by_leaf.setdefault(Path(name).name,[]).append(name)
                    records=[p for p in names if Path(p).name in ("receipt.json","check.json")]
                    for rec in records:
                        report=json.loads(z.read(rec))
                        tool=str(report.get("compiler",report.get("lean",report.get("lean_version",""))))
                        if compiler not in tool:continue
                        stock_only=unrestricted and (report.get("formal")!=formal or report.get("mathlib")!=mathlib)
                        # Pure Lean closures use the pinned compiler and need no project metadata.
                        reprs=report.get("modules",{})
                        if not isinstance(reprs,dict):continue
                        for n,item in reprs.items():
                            if n not in need or not isinstance(item,dict):continue
                            if stock_only and not stock_closure(n):continue
                            if item.get("exit",item.get("exit_status",1))!=0 or item.get("accepted",True) is False:continue
                            expect=item.get("olean_sha256",item.get("object_sha256"))
                            loghash=item.get("stdout_sha256")
                            if not expect or not loghash:continue
                            paths_lean=[p for p in by_leaf.get(n+".lean",[]) if p[:-5]+".olean" in names]
                            logs=by_leaf.get(n+".log",[])
                            for p in paths_lean:
                                raw=z.read(p)
                                if blob(raw)!=source[n]:continue
                                obj=z.read(p[:-5]+".olean")
                                if sh(obj)!=expect:continue
                                stdout=next((z.read(l) for l in logs if sh(z.read(l))==loghash),None)
                                if stdout is None:continue
                                ax=grade_log(n,raw,stdout)
                                loc=work/"native-cache"/str(aid);loc.mkdir(exist_ok=True,parents=True)
                                (loc/(n+".olean")).write_bytes(obj)
                                for suffix in (".olean.private",".olean.server",".ir"):
                                    member=p[:-5]+suffix
                                    if member in names:(loc/(n+suffix)).write_bytes(z.read(member))
                                (loc/(n+".log")).write_bytes(stdout)
                                found[n]={"source":source[n],"object":expect,"loghash":loghash,"axioms":ax,
                                    "where":loc,"run":rid,"artifact":aid,"command":item.get("cmd",item.get("command")),
                                    "imports":item.get("import_objects",item.get("imports"))}
                                break
                summary["artifacts"][str(aid)]={"run":rid,"head":commit,"sha256":digest,"modules":len(found)}
                # Unchanged original import closures can be inherited from
                # older donor formats that did not record import object hashes.
                old_verified={}
                def closed(n):
                    if n in old_verified:return old_verified[n]
                    if n not in found:return False
                    if found[n]["imports"] is not None:return True
                    ok=all(closed(crate) for crate in deps[n])
                    old_verified[n]=ok;return ok
                for n,item in found.items():
                    if not closed(n):
                        continue
                    if item["imports"] is None:
                        # Older checker formats omitted import digests. Their own
                        # complete archive still contains the objects from that build.
                        # Bind the child to those exact parents before activation.
                        item = dict(item, imports={d: found[d]["object"] for d in deps[n]})
                    candidates.setdefault(n,[]).append(item)
                print("Checked donor",rid,aid,len(found),flush=True)
            except Exception as err:
                summary["artifacts"][str(aid)]={"run":rid,"ignored":str(err)}
                print("Cannot reuse donor artifact",aid,str(err),flush=True)
            finally:
                if tmp.exists():tmp.unlink()
refresh()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",
    *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])),LEAN_NUM_THREADS="1")
def activate(n,item):
    dep_hash={d:accepted[d] for d in deps[n]}
    if item["imports"] is not None and item["imports"]!=dep_hash:return False
    for f in item["where"].glob(n+".*"):
        if f.name.endswith(".log"):continue
        shutil.copyfile(f,work/f.name)
    accepted[n]=item["object"]
    # Keep the source, object and log in each stage artifact so later shards need only this archive.
    for f in item["where"].glob(n+".*"):
        if f.name.endswith(".log"):shutil.copyfile(f,receipt/"logs"/f.name)
        else:shutil.copyfile(f,receipt/"objects"/f.name)
    shutil.copyfile(work/(n+".lean"),receipt/"objects"/(n+".lean"))
    summary["modules"][n]={"source_blob":source[n],"exit_status":0,"accepted":True,"command":item["command"],"reused_artifact":item["artifact"],"reused_run":item["run"],
        "object_sha256":item["object"],"stdout_sha256":item["loghash"],"axioms":item["axioms"],"import_objects":dep_hash}
    return True
def locally(n):
    src=work/(n+".lean");raw=src.read_bytes()
    cmd=["lean","-j1","-s","65536","-o",n+".olean",n+".lean"]
    pr=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    stdout=pr.stdout;(receipt/"logs"/(n+".log")).write_bytes(stdout)
    rec={"source_blob":source[n],"stdout_sha256":sh(stdout),"exit_status":pr.returncode,"command":cmd,
         "import_objects":{d:accepted[d] for d in deps[n]}}
    if pr.returncode==0:
        try:
            rec["axioms"]=grade_log(n,raw,stdout)
            out=work/(n+".olean");rec["object_sha256"]=sh(out.read_bytes());rec["accepted"]=True
            for suffix in (".lean",".olean",".olean.private",".olean.server",".ir"):
                f=work/(n+suffix)
                if f.is_file():shutil.copyfile(f,receipt/"objects"/f.name)
        except AssertionError as ex:
            rec.update(accepted=False,diagnostic=str(ex))
    if not rec.get("accepted"):
        print("FAILED",n,stdout.decode(errors="replace")[:18000],rec.get("diagnostic",""),flush=True)
    return n,rec
# Compute only proofs with satisfied dependencies. If a prerequisite fails,
# unrelated inputs continue and the final report identifies blocked modules.
failed=set();last_fetch=time.monotonic();t0=time.monotonic()
timed_out=False
while True:
    just=True
    while just:
        just=False
        for n in sorted(need-accepted.keys()-failed):
            if not set(deps[n])<=accepted.keys():continue
            if any(activate(n,a) for a in candidates.get(n,[])):just=True
    runnable=sorted((n for n in need-accepted.keys()-failed if set(deps[n])<=accepted.keys()),key=lambda n:(generated[n],n))
    if not runnable:break
    if time.monotonic()-t0>int(os.environ.get("CAPPED_STAGE_SECONDS","17700")):
        timed_out=True;break
    # Keep the Windows Mathlib memory footprint below the runner's hard limit.
    # Use at most two simultaneous Lean kernels.
    if time.monotonic()-last_fetch>420:refresh();last_fetch=time.monotonic()
    chunk=runnable[:9]
    workers=2
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for n,rec in pool.map(locally,chunk):
            summary["modules"][n]=rec
            if rec.get("accepted"):accepted[n]=rec["object_sha256"]
            else:failed.add(n)
    summary["current"]={"accepted":len(accepted),"failed":len(failed),"needed":len(need)}
    save(receipt/"receipt.json",summary)
    print(stage,shard,summary["current"],flush=True)
remaining=sorted(need-accepted.keys()-failed)
summary.update(timed_out=timed_out,failed=sorted(failed),blocked={n:[d for d in deps[n] if d not in accepted] for n in remaining},
               complete=all(n in accepted for n in targets))
save(receipt/"receipt.json",summary)
if not summary["complete"]:sys.exit(1)
