"""Authenticate native regional objects, then ask the pinned Lean kernel to check the closed H1 theorem."""
import argparse,base64,hashlib,io,json,lzma,os,re,shutil,subprocess,tarfile,tempfile,time,zipfile
from pathlib import Path

WS=Path(os.environ.get("GITHUB_WORKSPACE",os.getcwd())).resolve()
WORKER=WS/"evidence/research/math-fleet/workers/w113"
FORMAL=WS/"formal"
OUT=WS/"integrated"
REPO="repos/tharunekam/math-work"
BASE="cf897bde0934deb069a1b2205766a03c07f71a5c"
FORMAL_REV="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB="0df444a360eaa60ab8c11dca51a86af692955474"
MOD="OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1"
TARGET="W113Vega13.pentagonLightVega13"
TYPE="OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1"
ALLOWED={"Classical.choice","propext","Quot.sound"}
C04_SHA="22cd9340d733b6b78b0b300a0a528494b0d0c885"
C08_SHA="973b72689a4955ae2b7fd67d7f48f8af137a3bb7"
REGION_MODULES=("H1Cells","H1CellAdditions","H1Cell12","H1Assembly")

def need(q,m):
    if not q:raise ValueError(m)
def run(*args,cwd=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,text=True).strip()
def api(path):return json.loads(run("gh","api",REPO+path))
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def write(p,d):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,sort_keys=True)+"\n")
def read(p):return json.loads(p.read_bytes())

def get_zip(art,dest):
    dest.parent.mkdir(parents=True,exist_ok=True)
    for attempt in range(4):
        with dest.open("wb") as out:
            p=subprocess.run(["gh","api",REPO+"/actions/artifacts/"+str(art["id"])+"/zip"],stdout=out)
        if p.returncode==0 and dest.stat().st_size==art["size_in_bytes"] and "sha256:"+sha(dest)==art["digest"]:
            return
        time.sleep(3+attempt*5)
    raise ValueError(f"artifact ZIP failed authentication: {art['id']}")

def artifacts(runid):
    result=[];page=1
    while True:
        part=api(f"/actions/runs/{runid}/artifacts?per_page=100&page={page}")["artifacts"]
        result+=part
        if len(part)<100:return result
        page+=1

def official_region(region,active_run,proof_commit):
    if region==0:
        rid=active_run;name=f"w113-kernel-verdict-{proof_commit}";expected=proof_commit
    elif region==8:
        rid=47499932264;name=f"w113-kernel-verdict-{C08_SHA}";expected=C08_SHA
    else:
        name="w113-C04-regional-objects-"+C04_SHA;expected=C04_SHA;rid=None
        listing=api("/actions/workflows/w113-export-regional.yml/runs?branch=research%2Fmath-fleet%2Fw113&per_page=100")
        for row in listing["workflow_runs"]:
            if row["conclusion"]=="success" and any(x["name"]==name and not x["expired"] for x in artifacts(row["id"])):
                rid=row["id"];break
        if rid is None:return None
    r=api(f"/actions/runs/{rid}")
    if region!=0:
        if r["status"]!="completed":return None
        need(r["conclusion"]=="success" and r["head_branch"]=="research/math-fleet/w113",f"regional producer failed: {rid}")
        if region==8:need(r["head_sha"]==expected,"incorrect C08 workflow commit")
    art=next((a for a in artifacts(rid) if a["name"]==name and not a["expired"]),None)
    if not art:return None
    return rid,art,expected

def recover(region,source):
    rid,art,commit=source;ident=f"C{region:02}";out=OUT/"sources"/ident;out.mkdir(parents=True,exist_ok=True)
    print("Before "+ident+" regional extraction, available bytes:",shutil.disk_usage(FORMAL).free,flush=True)
    zipped=out/"original.zip";get_zip(art,zipped)
    with zipfile.ZipFile(zipped) as z:
        need(z.testzip() is None,"damaged regional archive")
        def member(base):
            found=[n for n in z.namelist() if Path(n).name==base]
            need(len(found)==1,f"ambiguous regional artifact member: {base}")
            return found[0]
        records=json.loads(z.read(member("W113Vega13-"+ident+"-olean.json")))
        verdict=json.loads(z.read(member("export-origin.json")))["previous_verdict"] if region==4 else json.loads(z.read(member("verdict.json")))
        tarpath=out/records["archive"]
        need(tarpath.parent==out and records["archive"]=="W113Vega13-"+ident+"-olean.tar.zst","bad regional archive name")
        with z.open(member(records["archive"])) as src,tarpath.open("wb") as dst:shutil.copyfileobj(src,dst,1<<20)
    zipped.unlink()
    need(verdict["verified"] and verdict["target"]=="W113Vega13."+ident+".solved" and set(verdict["axioms"])<=ALLOWED,"unverified region")
    need(records["theorem"]==verdict["target"] and records["github_sha"]==commit and records["upstream"]==BASE and
         records["mathlib"]==MATHLIB and records["formal"]==FORMAL_REV and records["source_sha256"]==verdict["source"],"regional environment")
    need(sha(tarpath)==records["sha256"] and tarpath.stat().st_size==records["bytes"],"regional objects changed")
    want=records["file_sha256"];seen=set()
    proc=subprocess.Popen(["zstd","-dc",str(tarpath)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=proc.stdout,mode="r|") as archive:
            for m in archive:
                name=m.name
                need(m.isfile() and name in want and name not in seen and re.fullmatch(r"H1\w+\.(?:olean(?:\.[a-z]+)?|ir|ilean)",name),"foreign regional object")
                seen.add(name);source=archive.extractfile(m);new=out/"object.tmp"
                with new.open("wb") as dst:shutil.copyfileobj(source,dst,1<<18)
                need(sha(new)==want[name],"regional object checksum mismatch")
                f=FORMAL/name
                if f.exists():
                    need(sha(f)==want[name],f"incompatible regional import: {name}");new.unlink()
                else:new.replace(f)
    finally:
        proc.stdout.close();need(proc.wait()==0,"failure decompressing regional objects")
    need(seen==set(want) and f"H1Cell{region:02}.olean" in want,"incomplete regional object tree")
    tarpath.unlink()
    receipt={"region":region,"run":rid,"artifact_id":art["id"],"zip_sha256":art["digest"],"object_archive_sha256":records["sha256"],
             "verified_files":want,"target":verdict["target"],"proof_source_sha256":verdict["source"],"axioms":verdict["axioms"]}
    write(out/"receipt.json",receipt)
    return receipt

def checked_lean(env,name):
    source=FORMAL/(name+".lean");log=OUT/(name+".log")
    with log.open("wb") as f:
        p=subprocess.run(["lean","-j1","-DautoImplicit=false","-o",name+".olean",name+".lean"],cwd=FORMAL,env=env,stdout=f,stderr=subprocess.STDOUT)
    need(p.returncode==0, f"{name} exited {p.returncode}: {log.read_text()[-3000:]}")
    return {"source_sha256":sha(source),"olean_sha256":sha(FORMAL/(name+".olean")),"exit":p.returncode}

def main():
    ap=argparse.ArgumentParser();ap.add_argument("proof_commit");args=ap.parse_args()
    OUT.mkdir(exist_ok=True);rid=int(os.environ["GITHUB_RUN_ID"])
    need(run("git","rev-parse","HEAD",cwd=FORMAL)==FORMAL_REV and
         run("git","rev-parse","HEAD",cwd=FORMAL/".lake/packages/mathlib")==MATHLIB and
         run("git","rev-parse","HEAD",cwd=WS/"checker")==BASE,"wrong checker or Formal Conjectures revision")
    prereq=FORMAL/"OMAReductions";prereq.mkdir(exist_ok=True)
    for p in (WS/"checker/reductions").glob("*.lean"):
        shutil.copyfile(p,prereq/("R_"+p.stem.replace(".","_")+".lean"))
    with (FORMAL/"lakefile.toml").open("a") as f:
        f.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    subprocess.run(["lake","build",MOD],cwd=FORMAL,check=True)
    regions={}
    for n in (0,4,8):
        found=official_region(n,rid,args.proof_commit);deadline=time.monotonic()+4*3600
        while not found and time.monotonic()<deadline:
            time.sleep(60);found=official_region(n,rid,args.proof_commit)
        need(found,f"missing positive C{n:02} export");regions[n]=recover(n,found)
    env=os.environ.copy()
    for key in ("LEAN_PATH","LD_LIBRARY_PATH"):
        value=run("lake","env","sh","-c",f'printf %s "${key}"',cwd=FORMAL)
        if key=="LEAN_PATH":
            built=str(FORMAL/".lake/build/lib/lean")
            value=":".join([built,*(v for v in value.split(":") if v not in (built,str(FORMAL))),str(FORMAL)])
        env[key]=value
    for n in REGION_MODULES:
        p=WORKER/"bridge"/(n+".lean.xz.b64")
        (FORMAL/(n+".lean")).write_bytes(lzma.decompress(base64.b64decode(p.read_bytes())))
    for n in ("H1After04","H1After08"):
        shutil.copyfile(WORKER/"release/physical/tools/assembly"/(n+".lean"),FORMAL/(n+".lean"))
    shutil.copyfile(Path(__file__).with_name("H1Complete.lean"),FORMAL/"H1Complete.lean")
    mods={n:checked_lean(env,n) for n in (*REGION_MODULES,"H1After04","H1After08","H1Complete")}
    log=(OUT/"H1Complete.log").read_text()
    match=re.search(re.escape(TARGET)+r"'? depends on axioms:\s*\[([^\]]*)\]",log,re.S)
    if match:axioms=sorted(k.strip() for k in match[1].split(",") if k.strip())
    else:need(TARGET in log and "does not depend on any axioms" in log,"missing kernel axiom trace");axioms=[]
    need(set(axioms)<=ALLOWED,"disallowed axiom")
    write(OUT/"full-H1-verdict.json",{"verified":True,"type":TYPE,"target":TARGET,"axioms":axioms,"modules":mods,
          "formal":FORMAL_REV,"mathlib":MATHLIB,"regime_upstream":BASE,"proof_commit":args.proof_commit,"regions":regions})
    print("Integrated H1 accepted",TARGET,axioms,flush=True)
if __name__=="__main__":main()
