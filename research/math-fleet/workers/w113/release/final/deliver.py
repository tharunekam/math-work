"""Authenticate the original ZIP receipts, register the exact upstream files, and publish when authorized."""
import base64,hashlib,json,os,shutil,subprocess,sys,tarfile,tempfile,time,zipfile
from pathlib import Path
from integrated import api,artifacts,get_zip,need,read,run,sha,write,TYPE,TARGET,ALLOWED,FORMAL_REV
import official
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
                trusted=(official.authorized_prior(r["run"],t,m) if hasattr(official,"authorized_prior")
                         else r["run"]==REPLACEMENT_RUN and t in m["current_physical_lint"])
                need(r["run"]==original["run"] and trusted and r["sha256"]==m["files"][t] and original["sha256"]==r["zip_sha256"],"wrong deferred source")
                with z.open(f"original-receipts/{aid}.zip") as inf,q.open("wb") as outf:shutil.copyfileobj(inf,outf)
                need(q.stat().st_size==original["bytes"] and "sha256:"+sha(q)==r["zip_sha256"],"altered original deferred receipt")
                with zipfile.ZipFile(q) as oz:
                    need(oz.testzip() is None and t in oz.read("targets.txt").decode().split() and json.loads(oz.read("manifest.json"))[t]==m["files"][t],"deferred target manifest mismatch")
                    checked=validate_lane(oz,t,m)
                rows[t]=dict(checked,run=r["run"],zip_id=aid,zip_sha256=r["zip_sha256"])
        fresh.append({"id":a["id"],"sha256":a["digest"],"bytes":a["size_in_bytes"],"targets":ts})
    need(set(rows)==set(m["files"]) and all(rows[t]["sha256"]==m["files"][t] for t in rows),"missing accepted official obligation")
    return rows,fresh

from publication import git, submit, bind_requirements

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
    shutil.copyfile(Path(__file__).with_name("resume_batches.py"),OUT/"resume_batches.py")
    shutil.copyfile(Path(__file__).with_name("publication.py"),OUT/"publication.py")
    shutil.copyfile(Path(__file__).with_name("publisher_intake.py"),OUT/"publisher_intake.py")
    results={}
    for part in plan:
        name=part["id"]
        requirements=bind_requirements(part,m["files"],raw)
        write(OUT/"batches"/name/"required-blobs.json",requirements)
        if part["after"]:
            results[name]={"status":"WAITING_FOR_PREREQUISITES","requires_batches":part["after"]}
            continue
        subset=dict(m,files={t:m["files"][t] for t in part["paths"]},preexisting=[],required_blobs=requirements)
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
              batch_plan="batch-plan.json",batch_packets="batches",resume_command="python3 resume_batches.py .",raw_receipts="receipt-zips",manifest="verified-manifest.json"))
    write(OUT/"publication.json",status);manifest={"status":status["status"],"upstream_base":m["upstream"],"proof_commit":region["proof_commit"],
          "target":ROOT,"full_H1":region,"official_files":m["files"],"source_archive_sha256":m["archive_sha256"],"tested_paths":rows,
          "source_archives":m["physical_archives"],"current_checker_zips":new,"original_checker_zips":m["original_receipt_archives"],
          "run":RUN,"worker_commit":os.environ["GITHUB_SHA"],"upstream_submission":status}
    write(OUT/"verified-manifest.json",manifest);shutil.copyfile(STAGE/"sources.tar.xz",OUT/"upstream-files.tar.xz")
    shutil.copyfile(WS/"integrated/full-H1-verdict.json",OUT/"full-H1-verdict.json")
    files={str(p.relative_to(OUT)):p for p in OUT.rglob("*") if p.is_file() and p.name!="registered-commit.json"}
    cs=register(files,manifest);write(OUT/"registered-commit.json",{"commit":cs,"status":status["status"]})
    if status["status"]=="READY_FOR_PUBLISH":
        from publisher_intake import stage_checkout,record_intake
        try:
            intake=stage_checkout(EVIDENCE,OUT,cs)
        except (OSError,subprocess.TimeoutExpired,RuntimeError,ValueError,KeyError) as error:
            intake={"status":"READY_FOR_PUBLISH","release":cs,"detail":str(error)[:400],
                    "command":"python3 publisher_intake.py <math-work-checkout> . "+cs}
        write(OUT/"publisher-intake.json",intake)
        if intake.get("head") or intake.get("status")=="ALREADY_COVERED":
            record_intake(EVIDENCE,cs,intake)
    print(status["status"],len(rows),"accepted",cs,flush=True)
if __name__=="__main__":main()
