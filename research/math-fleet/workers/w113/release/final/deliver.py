"""Authenticate the original ZIP receipts, register the exact upstream files, and publish when authorized."""
import base64,hashlib,json,os,shutil,subprocess,sys,tarfile,tempfile,time,zipfile
from pathlib import Path
from integrated import api,artifacts,get_zip,need,read,run,sha,write,TYPE,TARGET,ALLOWED,FORMAL_REV
from official import WS,EVIDENCE,W,STAGE,ROOT,load_sources,check_tree,REPLACEMENT_RUN
sys.path.insert(0,str(W/"search"))
import endpoint_frontier as ep
from endpoint_c00_export import registered_parts

OUT=WS/"delivery";RUN=int(os.environ.get("GITHUB_RUN_ID",0));BRANCH="research/math-fleet/w113"
DEST=Path("research/math-fleet/workers/w113/delivery")
FORK="tharunekam/open-math-agents";UPSTREAM="lefttosolve2/open-math-agents"

def validate_lane(z,t,m):
    p=Path(t).stem+"/"
    def text(n):return z.read(n).decode().strip()
    lint=json.loads(text(p+"lint.json"));verdict=json.loads(text(p+"verdict.json"))
    need(lint["ok"] and lint["file"]==t and verdict["file"]==t and verdict["verdict"]=="accepted" and
         text(p+"exit-code.txt")=="0" and text(p+"source.sha256").split()[0]==m["files"][t],"unaccepted new target")
    cmd=text(p+"command.txt").split()
    need(cmd[:3]==["bash","tools/check.sh",t],"modified official check command")
    return {"sha256":m["files"][t],"reason":verdict["reason"],"command":cmd}

def accepted(m,region):
    need(region["verified"] and region["type"]==TYPE and region["target"]==TARGET and set(region["axioms"])<=ALLOWED and
         region["formal"]==m["formal"] and region["mathlib"]==m["mathlib"],"no complete regional Lean theorem")
    need(region["proof_commit"]==os.environ["PROOF_COMMIT"],"unmatched certified C00 commit")
    rows=dict(m["reused_verdicts"]);rawdir=OUT/"receipt-zips";rawdir.mkdir(parents=True,exist_ok=True)
    for old in m["original_receipt_archives"]:
        src=STAGE/"original-receipts"/f"{old['id']}.zip"
        need(src.is_file() and "sha256:"+sha(src)==old["sha256"],"earlier raw ZIP was not retained")
        shutil.copyfile(src,rawdir/src.name)
    found=artifacts(RUN);fresh=[]
    name="w113-h1-integrated-"+os.environ["GITHUB_SHA"]
    native=[a for a in found if a["name"]==name and not a["expired"]]
    need(len(native)==1,"missing original integrated Lean receipt")
    a=native[0];p=rawdir/f"native-full-H1-{a['id']}.zip";get_zip(a,p)
    with zipfile.ZipFile(p) as z:
        need(z.testzip() is None and json.loads(z.read("full-H1-verdict.json"))==region and "H1Complete.log" in z.namelist(),
             "integrated original receipt disagrees with the full theorem")
    fresh.append({"id":a["id"],"sha256":a["digest"],"bytes":a["size_in_bytes"],"kernel_target":TARGET})
    for part,ts in enumerate(m["assignments"]):
        name=f"w113-h1-final-official-{part}-{os.environ['GITHUB_SHA']}"
        matches=[a for a in found if a["name"]==name and not a["expired"]];need(len(matches)==1,"missing exact checker ZIP: "+name)
        a=matches[0];p=rawdir/f"{a['id']}.zip";get_zip(a,p)
        with zipfile.ZipFile(p) as z:
            need(z.testzip() is None and z.read("targets.txt").decode().split()==ts,"checker lane ownership")
            versions=z.read("versions.txt").decode();need(m["upstream"] in versions and m["formal"] in versions,"wrong current checker versions")
            manifest=json.loads(z.read("manifest.json"));need(manifest=={s:m["files"][s] for s in ts},"wrong checked SHA list")
            prior=json.loads(z.read("prior-official.json")) if "prior-official.json" in z.namelist() else {}
            need(set(prior)<=set(ts),"unexpected deferred paths")
            for t in ts:
                need(t not in rows,"duplicate verdict")
                if t not in prior:
                    rows[t]=dict(validate_lane(z,t,m),run=RUN,zip_id=a["id"],zip_sha256=a["digest"])
                    continue
                r=prior[t];aid=r["zip_id"];original=r["original_archive"];q=rawdir/f"{aid}.zip"
                need(r["run"]==original["run"]==REPLACEMENT_RUN and r["sha256"]==m["files"][t] and original["sha256"]==r["zip_sha256"],"wrong deferred source")
                with z.open(f"original-receipts/{aid}.zip") as inf,q.open("wb") as outf:shutil.copyfileobj(inf,outf)
                need(q.stat().st_size==original["bytes"] and "sha256:"+sha(q)==r["zip_sha256"],"altered original deferred receipt")
                with zipfile.ZipFile(q) as oz:
                    need(oz.testzip() is None and t in oz.read("targets.txt").decode().split() and json.loads(oz.read("manifest.json"))[t]==m["files"][t],"deferred target manifest mismatch")
                    checked=validate_lane(oz,t,m)
                rows[t]=dict(checked,run=REPLACEMENT_RUN,zip_id=aid,zip_sha256=r["zip_sha256"])
        fresh.append({"id":a["id"],"sha256":a["digest"],"bytes":a["size_in_bytes"],"targets":ts})
    need(set(rows)==set(m["files"]) and all(rows[t]["sha256"]==m["files"][t] for t in rows),"missing accepted official obligation")
    return rows,fresh

def git(cwd,*args,data=None,env=None,check=True):
    q=subprocess.run(["git","-C",str(cwd),*map(str,args)],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,timeout=900)
    if check and q.returncode:raise RuntimeError(f"Git operation {args[0]} failed: "+q.stderr.decode(errors="replace")[-420:])
    return q

def submit(m,src,title,body,branch):
    token=os.getenv("W113_PUBLISH_TOKEN") or os.getenv("GH_TOKEN")
    base=m["upstream"]
    status={"status":"READY_FOR_PUBLISH","fork":FORK,"upstream":UPSTREAM,"base":base,"branch":branch}
    if not token:return dict(status,detail="The job has a worker-repository credential only.")
    env=dict(os.environ,GH_TOKEN=token)
    def external(path):
        try:p=subprocess.run(["gh","api","repos/"+path],env=env,capture_output=True,timeout=90)
        except (OSError,subprocess.TimeoutExpired):return None
        return json.loads(p.stdout) if p.returncode==0 else None
    def existing():
        prs=external(UPSTREAM+"/pulls?state=all&base=main&head=tharunekam%3A"+branch)
        return next((x for x in (prs or []) if x["head"]["ref"]==branch),None)
    known=existing()
    if known:return dict(status,status="MERGED" if known.get("merged_at") else "SUBMITTED" if known["state"]=="open" else "CLOSED",url=known["html_url"])
    permissions=external(FORK)
    if not permissions or not permissions.get("permissions",{}).get("push"):return dict(status,detail="The authenticated repository credential cannot write the submission fork.")
    head=external(UPSTREAM+"/git/ref/heads/main")
    if not head or head["object"]["sha"]!=base:return dict(status,detail="Upstream advanced after this exact official check; verify the new base before filing.")
    work=Path(tempfile.mkdtemp());gen=dict(env,GIT_TERMINAL_PROMPT="0",GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                  GIT_CONFIG_VALUE_0="AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+token).encode()).decode())
    try:
        git(work,"init","--quiet");git(work,"remote","add","origin","https://github.com/"+UPSTREAM+".git");git(work,"remote","add","submission","https://github.com/"+FORK+".git")
        git(work,"fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin",base,env=gen)
        git(work,"read-tree",base,env=gen)
        for t,wanted in m["files"].items():
            f=src/t;need(sha(f)==wanted,"source changed before fork delivery")
            oid=git(work,"hash-object","-w",f).stdout.decode().strip();git(work,"update-index","--add","--cacheinfo",f"100644,{oid},{t}",env=gen)
        tree=git(work,"write-tree",env=gen).stdout.decode().strip();changed=git(work,"diff-tree","-r","--no-commit-id","--name-only",base,tree,env=gen).stdout.decode().splitlines()
        need(set(changed)==set(m["files"])-set(m["preexisting"]),"unexpected fork edits")
        if not changed:return dict(status,status="ALREADY_UPSTREAM")
        git(work,"config","user.name","W113 research worker");git(work,"config","user.email","w113@users.noreply.github.com")
        commit=git(work,"commit-tree",tree,"-p",base,data=(title+"\n").encode(),env=gen).stdout.decode().strip()
        ref="refs/heads/"+branch;remote=git(work,"ls-remote","submission",ref,env=gen).stdout.decode().split()
        if remote:
            git(work,"fetch","--quiet","--no-tags","--depth=1","submission",ref,env=gen)
            if git(work,"rev-parse","FETCH_HEAD^{tree}").stdout.decode().strip()!=tree:return dict(status,detail="A different fork tree occupies the submission branch.")
            commit=remote[0]
        else:
            result=git(work,"push","--quiet","submission",f"{commit}:{ref}",env=gen,check=False)
            observed=git(work,"ls-remote","submission",ref,env=gen).stdout.decode().split()
            if not observed or observed[0]!=commit:return dict(status,detail="The submission fork did not confirm the checked commit.")
        status["fork_commit"]=commit
        for attempt in range(2):
            prior=existing()
            if prior:return dict(status,status="MERGED" if prior.get("merged_at") else "SUBMITTED" if prior["state"]=="open" else "CLOSED",url=prior["html_url"])
            try:p=subprocess.run(["gh","pr","create","--repo",UPSTREAM,"--base","main","--head","tharunekam:"+branch,"--title",title,"--body-file",str(body)],env=env,cwd=work,capture_output=True,timeout=120)
            except (OSError,subprocess.TimeoutExpired):
                prior=existing()
                if prior:return dict(status,status="MERGED" if prior.get("merged_at") else "SUBMITTED" if prior["state"]=="open" else "CLOSED",url=prior["html_url"])
                return dict(status,detail="The fork commit is confirmed; GitHub did not confirm whether it created the pull request.")
            prior=existing()
            if prior:return dict(status,status="MERGED" if prior.get("merged_at") else "SUBMITTED" if prior["state"]=="open" else "CLOSED",url=prior["html_url"])
            if p.returncode==0:return dict(status,status="SUBMITTED",url=p.stdout.decode().strip())
            if b"502" not in p.stderr and b"timeout" not in p.stderr.lower():break
            time.sleep(5)
        return dict(status,detail="The fork commit is confirmed; upstream did not confirm a pull request.")
    finally:shutil.rmtree(work,ignore_errors=True)

def register(files,manifest):
    expected=DEST/"verified-manifest.json";index={}
    with tempfile.TemporaryDirectory() as temp:
        directory=Path(temp)
        for rel,file in files.items():
            for part,local in registered_parts(DEST/rel,file,directory):
                index[part]=git(EVIDENCE,"hash-object","-w",local).stdout.decode().strip()
        for attempt in range(20):
            git(EVIDENCE,"fetch","--quiet","--depth=1","--filter=blob:none","origin","refs/heads/"+BRANCH)
            head=git(EVIDENCE,"rev-parse","FETCH_HEAD").stdout.decode().strip()
            previous=git(EVIDENCE,"ls-tree",head,"--",expected).stdout
            if previous:
                prior=json.loads(git(EVIDENCE,"show",f"{head}:{expected}").stdout)
                need(prior["official_files"]==manifest["official_files"] and prior["full_H1"]["target"]==TARGET,"conflicting prior release")
                return head
            with tempfile.TemporaryDirectory() as t:
                env=dict(os.environ,GIT_INDEX_FILE=str(Path(t)/"index"));git(EVIDENCE,"read-tree",head,env=env)
                lines=b"".join(f"100644 {oid}\t{p}\n".encode() for p,oid in sorted(index.items(),key=lambda x:str(x[0])))
                git(EVIDENCE,"update-index","--index-info",data=lines,env=env)
                tree=git(EVIDENCE,"write-tree",env=env).stdout.decode().strip()
                cs=git(EVIDENCE,"commit-tree",tree,"-p",head,data=b"Register the complete kernel-checked pentagon-light Vega13 H1 submission\n").stdout.decode().strip()
                if git(EVIDENCE,"push","--quiet","origin",f"{cs}:refs/heads/{BRANCH}",check=False).returncode==0:return cs
            time.sleep(min(15,attempt+1))
    raise RuntimeError("worker release was not registered; the exact delivery remains in the Actions artifact")

def main():
    OUT.mkdir(parents=True,exist_ok=True);m=read(STAGE/"manifest.json");region=read(WS/"integrated/full-H1-verdict.json")
    need(sha(STAGE/"sources.tar.xz")==m["archive_sha256"] and m["closed_tree"],"proposal packet changed")
    raw=OUT/"upstream-files";load_sources(STAGE/"sources.tar.xz",raw);check_tree(raw,m["files"])
    rows,new=accepted(m,region)
    from batch_plan import make_plan, write_packets
    plan=make_plan(m["files"],m["preexisting"],ROOT)
    write_packets(OUT,plan,ROOT,RUN,m["upstream"],rows)
    results={}
    for part in plan:
        name=part["id"]
        if part["after"]:
            results[name]={"status":"WAITING_FOR_PREREQUISITES","requires_batches":part["after"]}
            continue
        subset=dict(m,files={t:m["files"][t] for t in part["paths"]},preexisting=[])
        directory=OUT/"batches"/name
        try:
            results[name]=submit(subset,raw,(directory/"PR-title.txt").read_text().strip(),
                                 directory/"PR-body.md",part["branch"])
        except (OSError,subprocess.TimeoutExpired,RuntimeError) as e:
            results[name]={"status":"READY_FOR_PUBLISH","detail":type(e).__name__}
    status={"status":"ALREADY_UPSTREAM" if not plan else
                     "MERGED" if all(r["status"] in ("MERGED","ALREADY_UPSTREAM") for r in results.values()) else
                     "SUBMITTED" if all(r["status"] in ("SUBMITTED","MERGED","ALREADY_UPSTREAM") for r in results.values()) else
                     "READY_FOR_PUBLISH","fork":FORK,"upstream":UPSTREAM,"base":m["upstream"],"batches":results}
    if status["status"]=="READY_FOR_PUBLISH":
        write(OUT/"READY_FOR_PUBLISH.json",dict(status,source_root="upstream-files",archive="upstream-files.tar.xz",
              batch_plan="batch-plan.json",batch_packets="batches",raw_receipts="receipt-zips",manifest="verified-manifest.json"))
    write(OUT/"publication.json",status);manifest={"status":status["status"],"upstream_base":m["upstream"],"proof_commit":region["proof_commit"],
          "target":ROOT,"full_H1":region,"official_files":m["files"],"source_archive_sha256":m["archive_sha256"],"tested_paths":rows,
          "source_archives":m["physical_archives"],"current_checker_zips":new,"original_checker_zips":m["original_receipt_archives"],
          "run":RUN,"worker_commit":os.environ["GITHUB_SHA"],"upstream_submission":status}
    write(OUT/"verified-manifest.json",manifest);shutil.copyfile(STAGE/"sources.tar.xz",OUT/"upstream-files.tar.xz")
    shutil.copyfile(WS/"integrated/full-H1-verdict.json",OUT/"full-H1-verdict.json")
    files={str(p.relative_to(OUT)):p for p in OUT.rglob("*") if p.is_file() and p.name!="registered-commit.json"}
    cs=register(files,manifest);write(OUT/"registered-commit.json",{"commit":cs,"status":status["status"]})
    print(status["status"],len(rows),"accepted",cs,flush=True)
if __name__=="__main__":main()
