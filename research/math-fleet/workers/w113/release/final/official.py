"""Restore every physical target, reuse exact compatible official verdicts, and check all remaining files."""
import argparse,base64,hashlib,heapq,io,json,lzma,math,os,re,shutil,subprocess,sys,tarfile,tempfile,zipfile
from pathlib import Path
import early_c00
from integrated import api,artifacts,get_zip,need,read,sha,write,run,FORMAL_REV,MATHLIB
WS=Path(os.environ.get("GITHUB_WORKSPACE",os.getcwd())).resolve()
CHECKER=WS/"checker";EVIDENCE=WS/"evidence";W=EVIDENCE/"research/math-fleet/workers/w113"
STAGE=WS/"proposal";RESULTS=WS/"results"
OLD="25c248ed94754e6a5aefc04211cdee17c6ff7b8c"
ROOT="Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1"
FIXED={4:"2ffbec3d3192a4b7c1323cdc5d4c6197a75ce71f4c6fce2fe5a61e80573d0518",8:"1894a62592c1fae1bdffe942f0e14b2d95438fec248aa54724e63a968a505818"}
PILOTS=(("four-strata-verification.json","paths",5,"975b968916ff135ef6e35da196889cdb9fcbfc86e0be9b025ee35b87ea68ff97"),
        ("three-strata-verification.json","test_paths",12,"aa943da65758e8809c2eec69b0c456d2730183b942e6d0c01c2086dade680a66"),
        ("C12-explicit-cut.json","targets",9,"755c49c16c2894729721635111d13e6909cbc10c17e9aae7c0bd943bc31b5603"))
REPLACEMENT_RUN=47503528689
RUNS=((47495300516,"fa2470480cf505e98a512c7e609716efcbf2fabf","w113-light-strata-"),
      (47496754867,"4a6a727ed994f32c28558f67287a3b4b5a2da994","w113-additional-strata-"),
      (47496150116,"c7374a33989fffd825a1cb7e550a392fa22c4edb","w113-c12-physical-0-"),
      (47497688121,"bbbe0467ba448a04fbd209a8bf9660f0f94d7961","w113-c12-signed-cut-"),
      (47500557749,"057e756203d9263c50c08d30a8c99a31e9f9cb05","w113-physical-c"),
      (REPLACEMENT_RUN,"d39c5dd8e373489e6b38a818a2fb452cfc035fb7","w113-physical-c"))
TOOLS=("tools/check.sh","tools/lint.py","tools/oma_stage.lean","tools/oma_audit.lean","tools/proof_checkout.py")
PREREQS=("Erdos128.erdos_128.R2","Erdos128.erdos_128.R2.H2.R2","Erdos128.erdos_128.R2.H2.R2.H2.R1","Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1")

def hashbytes(b):return hashlib.sha256(b).hexdigest()
def safe_name(n):
    p=Path(n);return len(p.parts)==2 and p.parts[0] in ("proofs","reductions") and re.fullmatch(r"Erdos128\.erdos_128(?:\.(?:R[1-9][0-9]?|H[1-4]))+\.lean",p.name)
def git_file(rev,p):
    q=subprocess.run(["git","-C",str(CHECKER),"show",f"{rev}:{p}"],capture_output=True)
    return q.stdout if q.returncode==0 else None
def add_tar(raw,m,targets,stage,proposed):
    need(hashbytes(raw)==m["sha256"],"source archive hash")
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:xz") as z:
        need(z.getnames()==m["paths"] and len(set(m["paths"]))==len(m["paths"]),"ordered source archive")
        for item in z:
            n=item.name;need(safe_name(n) and item.isfile() and 0<item.size<=524288,"invalid original-checker source")
            b=z.extractfile(item).read();need(hashbytes(b)==m["files"][n],"source checksum")
            p=stage/n;p.parent.mkdir(parents=True,exist_ok=True)
            if p.exists():need(p.read_bytes()==b,f"source packages disagree on {n}")
            else:p.write_bytes(b)
    for n in targets:
        need(n in m["files"] and n not in proposed,f"invalid or overlapping target {n}")
        proposed[n]=m["files"][n]
def load_parts(directory,region):
    m=read(directory/"manifest.json")
    need(m["region"]==region,"wrong physical region")
    buf=bytearray()
    for i,part in enumerate(m["parts"]):
        need(part["path"]==f"sources-{i:02d}.xz.b64","unexpected physical source part")
        data=base64.b64decode((directory/part["path"]).read_bytes().strip(),validate=True)
        need(len(data)==part["bytes"] and hashbytes(data)==part["sha256"],"source part mismatch");buf.extend(data)
    return bytes(buf),m
def physical_assets(marker):
    certificate=WS/"certificate"
    for p,ent in marker["delivery"].items():
        parts=ent["git_paths"]
        if p.endswith("/H1Cell00-canonical.json.xz"):continue
        if p.endswith("-modules.tar.xz") or p.endswith("-lowering.json"):
            dest=STAGE/"generator-inputs"/Path(p).name;dest.parent.mkdir(parents=True,exist_ok=True)
            if parts==[p]:shutil.copyfile(certificate/p,dest)
            else:
                indexes=[i for i in parts if i.endswith(".parts.json")];need(len(indexes)==1,"missing split archive index")
                idx=read(certificate/indexes[0]);need(idx["sha256"]==ent["sha256"],"split index")
                with dest.open("wb") as dst:
                    for part in idx["parts"]:
                        f=certificate/part["path"];need(sha(f)==part["sha256"],"split content");dst.write(f.read_bytes())
            need(sha(dest)==ent["sha256"],"wrong physical generator input")
    inputs=STAGE/"generator-inputs"
    return next(inputs.glob("*-modules.tar.xz")),next(inputs.glob("*-lowering.json"))
def check_tree(sources,files):
    seen=set()
    def visit(node):
        leaf=f"proofs/{node}.lean";red=f"reductions/{node}.R1.lean"
        present=[p for p in (leaf,red) if p in files];need(len(present)==1,f"unclosed or duplicate official obligation {node}")
        p=present[0];need(p not in seen,"repeated official obligation");seen.add(p)
        if p==red:
            s=(sources/p).read_text()
            ids=[int(x) for x in re.findall(r"(?m)^\s*(?:noncomputable\s+)?def H([1-4])\b",s)]
            need(ids==list(range(1,len(ids)+1)) and 2<=len(ids)<=4,f"unexpected reduction telescope in {p}")
            for k in ids:visit(node+f".R1.H{k}")
    visit(ROOT);need(seen==set(files),f"unreachable official targets: {set(files)-seen}")
def compatible(base):
    subprocess.run(["git","-C",str(CHECKER),"fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin",OLD],check=True)
    pr=[f"reductions/{n}.lean" for n in PREREQS]
    same={}
    for p in (*TOOLS,*pr):
        a,b=git_file(OLD,p),git_file(base,p);same[p]=a is not None and a==b
    def entry(rev):
        d=json.loads(git_file(rev,"data/catalog.json"))
        return d["meta"]["upstreamCommit"],[v for v in d["problems"] if v["id"]=="Erdos128.erdos_128"]
    source=entry(OLD);same["catalog_entry"]=entry(base)==source and source[0]==FORMAL_REV and len(source[1])==1
    return same
def collect_prior(proposed,current_lint,compat,runs=RUNS,early=None):
    reused={};archives=[]
    for rid,expected,prefix in runs:
        info=api(f"/actions/runs/{rid}");need(info["head_sha"]==expected,"incorrect existing checker run")
        for a in artifacts(rid):
            if a["expired"] or not a["name"].startswith(prefix) or not a["name"].endswith(expected):continue
            out=STAGE/"original-receipts"/f"{a['id']}.zip";get_zip(a,out);accepted=[]
            with zipfile.ZipFile(out) as z:
                need(z.testzip() is None,"damaged original official ZIP")
                names=set(z.namelist())
                if not {"versions.txt","manifest.json"}<=names or not {"target.txt","targets.txt"}&names:continue
                readtext=lambda n:z.read(n).decode().strip()
                versions=readtext("versions.txt");need(OLD in versions and FORMAL_REV in versions,"prior checker versions")
                many="targets.txt" in names
                ts=readtext("targets.txt" if many else "target.txt").splitlines();m=json.loads(readtext("manifest.json"))
                if rid in (47500557749,REPLACEMENT_RUN):
                    if "allocation.json" not in names:continue
                    alloc=json.loads(readtext("allocation.json"));need(alloc["archive_sha256"]==FIXED[alloc["region"]],"prior physical package changed")
                if early is not None and rid==early['run']:
                    need(re.fullmatch(re.escape(early_c00.PREFIX)+r'[0-9]+-'+expected,a['name']), 'incorrect early C00 artifact name')
                    alloc=json.loads(readtext('allocation.json'))
                    need(alloc['region']==0 and alloc['archive_sha256']==early['archive_sha256'] and
                         alloc['package_commit']==early['package_commit'] and 1<=len(ts)<=4 and len(set(ts))==len(ts) and
                         all(t in early['targets'] and m.get(t)==early['targets'][t] for t in ts),'wrong early C00 source allocation')
                for path in ts:
                    if path not in proposed or m.get(path)!=proposed[path]:continue
                    pre=Path(path).stem+"/" if many else ""
                    if any(pre+k not in names for k in ("verdict.json","lint.json","command.txt","exit-code.txt")):continue
                    v=json.loads(readtext(pre+"verdict.json"));l=json.loads(readtext(pre+"lint.json"))
                    if v.get("verdict")!="accepted" or not l.get("ok") or readtext(pre+"exit-code.txt")!="0":continue
                    need(v["file"]==path==l["file"],"prior verdict path mismatch")
                    cmd=readtext(pre+"command.txt").split()
                    need(cmd[:3]==["bash","tools/check.sh",path],"different prior checker command")
                    src=readtext(pre+"source.sha256") if pre+"source.sha256" in names else versions
                    need(proposed[path] in src,"prior checked file hash mismatch")
                    accepted.append(path)
                    if all(compat.values()) and l==current_lint[path]:
                        prior={"sha256":proposed[path],"run":rid,"zip_id":a["id"],"zip_sha256":a["digest"],"command":cmd}
                        retained=reused.get(path)
                        need(retained is None or retained["sha256"]==prior["sha256"],"conflicting prior proofs")
                        reused[path]=prior
            archives.append({"id":a["id"],"name":a["name"],"run":rid,"sha256":a["digest"],"bytes":a["size_in_bytes"],"accepted":accepted})
    return reused,archives
def deterministic_tar(directory,paths,out):
    with tarfile.open(out,"w:xz",preset=3,format=tarfile.PAX_FORMAT) as tar:
        for n in sorted(paths):
            f=directory/n;t=tarfile.TarInfo(n);t.size=f.stat().st_size;t.mode=0o644;t.mtime=0
            with f.open("rb") as s:tar.addfile(t,s)
def load_sources(archive,root):
    with tarfile.open(archive) as tar:
        for n in tar:
            need(n.isfile() and safe_name(n.name) and 0<n.size<=524288,"unsafe official bundle")
            f=root/n.name;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(tar.extractfile(n).read())
def limited_lanes(targets,source):
    if not targets:return []
    count=(len(targets)+3)//4
    jobs=[[] for _ in range(count)]
    available=[(0,i) for i in range(count)]
    for target in sorted(targets,key=lambda t:(-(source/t).stat().st_size,t)):
        load,i=heapq.heappop(available)
        jobs[i].append(target)
        if len(jobs[i])<4:heapq.heappush(available,(load+(source/target).stat().st_size+20000,i))
    for lane in jobs:lane.sort(key=lambda n:(n.count("."),n))
    return jobs

def windows(start,length):
    chunks=[{"start":i,"count":min(256,start+length-i)} for i in range(start,start+length,256)]
    need(len(chunks)<=256,"actual proposal exceeds 262144 per-phase official files")
    return {"include":chunks or [{"start":0,"count":0}]}

def wait_physical():
    import time
    ref=RUNS[-1];early=early_c00.registered()
    end=time.monotonic()+280*60
    while True:
        r=api(f"/actions/runs/{REPLACEMENT_RUN}")
        need(r["head_sha"]==ref[1] and r["head_branch"]=="research/math-fleet/w113","foreign physical checker")
        terminal=(r['status']=='completed' and early_c00.run_status(early)=='completed')
        if terminal or time.monotonic()>=end:
            with open(os.environ["GITHUB_OUTPUT"],"a") as f:print("terminal="+str(terminal).lower(),file=f)
            return
        time.sleep(60)

def authorized_prior(run_id,target,manifest):
    fields=manifest.get('external_target_sha256',{})
    expected=manifest['files'].get(target)
    if not expected:return False
    if run_id==REPLACEMENT_RUN:
        return any(fields.get(str(r),{}).get(target)==expected for r in (4,8))
    early=manifest.get('early_c00',{})
    return run_id==early.get('run') and early.get('targets',{}).get(target)==expected

def reconcile():
    m=read(STAGE/"manifest.json");pending=m["current_physical_lint"]
    info=api(f"/actions/runs/{REPLACEMENT_RUN}");need(info["status"]=="completed","physical ownership still active")
    early=m['early_c00'];need(early_c00.run_status(early)=='completed','early C00 producer still active')
    prior,archives=collect_prior({t:m['files'][t] for t in pending},pending,m['identical_inputs'],(*RUNS[-1:],early_c00.source_run(early)),early)
    need(all(authorized_prior(r['run'],t,m) for t,r in prior.items()),'unexpected physical producer for a deferred file')
    by_id={a["id"]:a for a in archives};output=WS/"deferred"
    for t,r in prior.items():r["original_archive"]=by_id[r["zip_id"]]
    write(output/"prior-official.json",prior)
    for aid in {r["zip_id"] for r in prior.values()}:
        shutil.copyfile(STAGE/"original-receipts"/f"{aid}.zip",output/f"{aid}.zip")

def prepare():
    STAGE.mkdir(exist_ok=True);source=STAGE/"source";proposed={};packs=[]
    marker=read(WS/"certificate/research/math-fleet/workers/w113/search/endpoint-c00-export/whole-cell-export.json")
    need(marker["whole_cell"] and marker["open_leaves"]==0,"unresolved canonical C00")
    archive,lowering=physical_assets(marker);out=STAGE/"C00";external_files=set();external_target_sha256={};early=None
    subprocess.run([sys.executable,"-S",str(W/"release/reproduce-C00.py"),"--worker",str(W),"--archive",str(archive),"--receipt",str(lowering),"--output",str(out)],check=True)
    for name,key,count,expected in PILOTS:
        p=read(W/"release"/name);raw=base64.b64decode(p["archive"],validate=True);ts=p[key]
        need(len(ts)==count and p["sha256"]==expected,"wrong pre-existing source register")
        add_tar(raw,p,ts,source,proposed);packs.append({"package":name,"source_sha256":p["sha256"],"targets":len(ts)})
    for region,dir_ in ((4,W/"release/physical/C04"),(8,W/"release/physical/C08"),(0,out)):
        raw,m=load_parts(dir_,region);ts=[r["file"] for r in m["physical_cases"]]
        if region in FIXED:
            need(m["sha256"]==FIXED[region] and len(ts)=={4:82,8:154}[region],"changed physical case family")
            external_target_sha256[str(region)]={t:m['files'][t] for t in ts}
        else:early=early_c00.bind(early_c00.registered(),m)
        external_files.update(ts)
        add_tar(raw,m,ts,source,proposed);packs.append({"region":region,"source_sha256":m["sha256"],"targets":len(ts)})
    check_tree(source,proposed)
    base=run("git","rev-parse","HEAD",cwd=CHECKER);compat=compatible(base);already=[]
    for f in source.rglob("*.lean"):
        path=str(f.relative_to(source));dst=CHECKER/path;original=git_file(base,path)
        if original is not None:need(original==f.read_bytes(),f"conflicting current upstream file: {path}");already.append(path)
        elif path not in proposed:raise ValueError(f"dependency is absent from official delivery: {path}")
        dst.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,dst)
    current_lint={}
    for path in sorted(proposed):
        resp=json.loads(run(sys.executable,"-I","tools/lint.py",path,"data/catalog.json",cwd=CHECKER));need(resp["ok"],f"current lint failed {path}");current_lint[path]=resp
    reused,archives=collect_prior(proposed,current_lint,compat,(*RUNS,early_c00.source_run(early)),early)
    pending=set(proposed)-set(reused)
    # Regional producers retain their assigned C00, C04 and C08 files until their runs terminate.
    late=sorted(pending & external_files)
    fresh=limited_lanes(pending-external_files,source);later=limited_lanes(late,source)
    jobs=fresh+later
    tar=STAGE/"sources.tar.xz";deterministic_tar(source,proposed,tar)
    manifest={"root":ROOT,"upstream":base,"original_upstream":OLD,"formal":FORMAL_REV,"mathlib":MATHLIB,"physical_archives":packs,
              "files":proposed,"preexisting":sorted(set(already)&set(proposed)),"closed_tree":True,"archive_sha256":sha(tar),"identical_inputs":compat,
              "early_c00":early,"external_target_sha256":external_target_sha256,"reused_verdicts":reused,"original_receipt_archives":archives,"assignments":jobs,"late_start":len(fresh),
              "current_physical_lint":{t:current_lint[t] for t in late}}
    write(STAGE/"manifest.json",manifest);print("official proposal",len(proposed),"reused",len(reused),"new",len(pending),flush=True)
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        for name,start,length in (("early",0,len(fresh)),("late",len(fresh),len(later))):
            print(name+"="+json.dumps(windows(start,length),separators=(",",":")),file=f)
            print("has_"+name+"="+str(bool(length)).lower(),file=f)
        print("upstream="+base,file=f)
def check(part):
    m=read(STAGE/"manifest.json");need(sha(STAGE/"sources.tar.xz")==m["archive_sha256"],"official proposal archive")
    need(run("git","rev-parse","HEAD",cwd=CHECKER)==m["upstream"],"wrong checker checkout")
    load_sources(STAGE/"sources.tar.xz",CHECKER)
    output=RESULTS/f"lane{part}";output.mkdir(parents=True,exist_ok=True);targets=m["assignments"][part]
    versions="\n".join([m["upstream"],m["formal"],run("lean","--version"),*(" ".join((sha(CHECKER/p),p)) for p in TOOLS)])+"\n"
    (output/"versions.txt").write_text(versions);(output/"targets.txt").write_text("\n".join(targets)+"\n");write(output/"manifest.json",{t:m["files"][t] for t in targets})
    failed=[];prior={}
    if part>=m["late_start"]:
        prior={t:r for t,r in read(WS/"deferred/prior-official.json").items() if t in targets}
        (output/"original-receipts").mkdir(exist_ok=True)
        for aid in {r["zip_id"] for r in prior.values()}:
            shutil.copyfile(WS/"deferred"/f"{aid}.zip",output/"original-receipts"/f"{aid}.zip")
        write(output/"prior-official.json",prior)
    for t in targets:
        if t in prior:continue
        dst=output/Path(t).stem;dst.mkdir();digest=sha(CHECKER/t);need(digest==m["files"][t],"official source mutated")
        (dst/"source.sha256").write_text(digest+"  "+t+"\n")
        cmd=["bash","tools/check.sh",t,str(dst/"verdict.json")];(dst/"command.txt").write_text(" ".join(cmd)+"\n")
        with (dst/"lint.json").open("wb") as f:q=subprocess.run([sys.executable,"-I","tools/lint.py",t,"data/catalog.json"],cwd=CHECKER,stdout=f)
        rc=q.returncode
        if rc==0:
            with (dst/"check.stdout").open("wb") as a,(dst/"check.stderr").open("wb") as b:
                rc=subprocess.run(cmd,cwd=CHECKER,stdout=a,stderr=b,env=dict(os.environ,OMA_FC=str(WS/"formal"))).returncode
        (dst/"exit-code.txt").write_text(str(rc)+"\n")
        if rc!=0 or not (dst/"verdict.json").is_file() or read(dst/"verdict.json").get("verdict")!="accepted":failed.append(t)
    need(not failed,"unaccepted official targets: "+repr(failed))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("phase",choices=("prepare","check","wait-physical","reconcile"));p.add_argument("--part",type=int);a=p.parse_args()
    if a.phase=="prepare":prepare()
    elif a.phase=="wait-physical":wait_physical()
    elif a.phase=="reconcile":reconcile()
    else:check(a.part)
