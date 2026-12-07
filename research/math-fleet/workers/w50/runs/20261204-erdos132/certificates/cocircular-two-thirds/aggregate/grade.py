"""Rebuild the TwoThirdsCircle dependency graph and retain one auditable receipt per stock Lean invocation."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
MAN = json.loads((HERE / "manifest.json").read_text())
WS = Path(os.environ["GITHUB_WORKSPACE"])
DATA = WS / "circle-aggregate"
BUILD = DATA / "objects"
SRC = DATA / "sources"
STATE = DATA / "records"
LOG = DATA / "logs"
CP = WS / "circle-checkpoint"
PROV = DATA / "providers"
PKT = DATA / "provider-packet"
MOD = {a["module"]: a for a in MAN["modules"]}
ALLOWED = set(MAN["allowed_axioms"])
BANNED = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|axiom)\b")
NAME = re.compile(r"(?:[A-Za-z][A-Za-z0-9_]*\.)*[A-Za-z][A-Za-z0-9_]*")
SCOPES = {
    "foundations": ["CirclePhase", "OldSpokeCosines", "PublishedCircleCenter",
                    "CircleSpokeDenseCriterion"],
    "small": ["SmallCardinalities"],
    "rows-a": [f"CircleSpokeRows{i:02}" for i in range(4)],
    "rows-b": [f"CircleSpokeRows{i:02}" for i in range(4,8)],
    "finite": ["SmallCardinalities", "CircleSpokeBank", "CircleSpokeCertifiedOrders",
               "CircleSpokeDenseApplication", "CircleSpokeAmbient"],
    "full": [MAN["endpoint"]],
}
EXPECTED = {"TwoThirdsCircle": MAN["required_final_axiom_reports"],
            "NineTenComplete": ["Erdos132.NineTenComplete.classify",
                                "Erdos132.NineTenComplete.nine_and_ten"]}
def fail(msg):
    raise RuntimeError(msg)
def enc(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
def hbytes(raw):
    return hashlib.sha256(raw).hexdigest()
def sha(path):
    with path.open("rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()
def writej(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix(".partial")
    tmp.write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
    tmp.replace(path)
def sh(args,cwd=None,env=None):
    return subprocess.check_output([str(x) for x in args],cwd=cwd,env=env,text=True).strip()
def local(name):
    if not NAME.fullmatch(name): fail(f"invalid module {name}")
    return Path(*name.split("."))
def source(name):
    return SRC / local(name).with_suffix(".lean")
def record_path(name):
    return STATE / (name+".json")
def record(name):
    p=record_path(name)
    return json.loads(p.read_text()) if p.exists() else None
def filtered(txt):
    out=[]; i=0; nesting=0; string=False
    while i<len(txt):
        if nesting:
            if txt.startswith("/-",i): nesting+=1; i+=2
            elif txt.startswith("-/",i): nesting-=1; i+=2
            else:
                if txt[i]=="\n": out.append("\n")
                i+=1
        elif string:
            if txt[i]=="\\": i+=2
            elif txt[i]=='"': string=False; i+=1
            else: i+=1
        elif txt.startswith("/-",i): nesting=1; out.append(" "); i+=2
        elif txt.startswith("--",i):
            pos=txt.find("\n",i)
            i=len(txt) if pos<0 else pos
        elif txt[i]=='"': string=True; out.append('""'); i+=1
        else: out.append(txt[i]); i+=1
    if nesting or string: fail("unterminated source comment or string")
    return "".join(out)
def get(repo,ref,path,want):
    cache=DATA/"raw"/want
    if cache.is_file() and sha(cache)==want: return cache.read_bytes()
    url=f"https://raw.githubusercontent.com/{repo}/{ref}/{path}"
    for attempt in range(5):
        try:
            req=urllib.request.Request(url,headers={"User-Agent":"w50-two-thirds-source-verifier"})
            with urllib.request.urlopen(req,timeout=90) as resp: raw=resp.read()
            if hbytes(raw)!=want: fail(f"immutable source mismatch {url}")
            cache.parent.mkdir(parents=True,exist_ok=True)
            cache.write_bytes(raw)
            return raw
        except (OSError,TimeoutError):
            if attempt==4: raise
            time.sleep(2**attempt)
def prepare_one(a):
    name=a["module"]
    raw=get(a["repo"],a["ref"],a["path"],a["sha256"])
    if a.get("blob") and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!=a["blob"]:
        fail("Git object mismatch "+name)
    text=raw.decode()
    if name=="OMAStatements.S_erdos_132":
        old=r"^theorem main :\n([\s\S]*?) := by\n  sorry\n"
        text,n=re.subn(old,lambda m:"def targetStatement : Prop :=\n"+m[1]+"\n",text,flags=re.M)
        if n!=1: fail("unrecognized canonical target")
    elif name=="OMAReductions.R_erdos_132_R1":
        if text.count("type_of% @OMA.S_erdos_132.main")!=1: fail("reduction target signature")
        text=text.replace("type_of% @OMA.S_erdos_132.main","OMA.S_erdos_132.targetStatement")
    if name in MAN["canonical_projection_sha256"]:
        original=DATA/"upstream-originals"/local(name).with_suffix(".lean")
        original.parent.mkdir(parents=True,exist_ok=True);original.write_bytes(raw)
    data=text.encode()
    expect=MAN["canonical_projection_sha256"].get(name,a["sha256"])
    if hbytes(data)!=expect: fail("unexpected input transform "+name)
    code=filtered(text)
    match=BANNED.search(code)
    if match: fail(f"{name}: prohibited token {match.group()}")
    imports=re.findall(r"^\s*(?:(?:public|private|meta) )*import (?:all )?([\w.]+)",code,re.M)
    if imports!=a["imports"]: fail(f"{name}: recorded import graph does not match source {imports}")
    dest=source(name);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
    return {"module":name,"raw_sha256":a["sha256"],"compiled_source_sha256":expect}
def prepare():
    for d in (BUILD,SRC,STATE,LOG,CP): d.mkdir(parents=True,exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        provenance=list(pool.map(prepare_one,MAN["modules"]))
    base=MAN["endpoint_source"]; pfx="research/math-fleet/workers/w50/runs/20261204-erdos132/"
    for item in MAN["provider"]["support_files"]:
        raw=get(MAN["repo"],base,item["path"],item["sha256"])
        goal=PKT/item["path"].removeprefix(pfx)
        goal.parent.mkdir(parents=True,exist_ok=True);goal.write_bytes(raw)
    version=sh(["lean","--version"])
    if "version 4.33.1" not in version or MAN["lean_commit"][:10] not in version: fail(version)
    for directory,want in [(WS/"formal",MAN["formal"]),(WS/"formal/.lake/packages/mathlib",MAN["mathlib"])]:
        if sh(["git","rev-parse","HEAD"],directory)!=want: fail(f"unexpected checkout {directory}")
    writej(DATA/"provenance.json",{"lean":version,"manifest_sha256":sha(HERE/"manifest.json"),
        "formal":MAN["formal"],"mathlib":MAN["mathlib"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"checker_revision":os.environ["GITHUB_SHA"],
        "workflow_ref":os.environ["GITHUB_WORKFLOW_REF"],"grade_script_sha256":sha(Path(__file__)),
        "checked_at_utc":time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime()),"sources":provenance})
    print(f"Verified {len(provenance)} pinned sources and {len(MAN['provider']['support_files'])} provider scripts and inputs",flush=True)
def audit(name,stdout):
    nohole="sorryAx" not in stdout and "declaration uses 'sorry'" not in stdout and 'declaration uses \x60sorry\x60' not in stdout
    reports={m[1]:[v.strip() for v in m[2].split(",") if v.strip()] for m in
             re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",stdout)}
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms",stdout): reports[m[1]]=[]
    marker=len(re.findall(r"depends on axioms:|does not depend on any axioms",stdout))
    requested=len(re.findall(r"^\s*#print\s+axioms\b",filtered(source(name).read_text()),re.M))
    disallowed=sorted({v for values in reports.values() for v in values}-ALLOWED)
    complete=(marker==requested and len(reports)==marker and set(EXPECTED.get(name,()))<=reports.keys())
    return nohole and complete and not disallowed,reports,disallowed
def order_for(roots):
    done=set();active=set();order=[]
    def visit(name):
        if name in done: return
        if name in active: fail("cyclic dependency "+name)
        active.add(name)
        if name!="NineTenComplete":
            for k in MOD[name]["imports"]:
                if k in MOD: visit(k)
                elif k.split(".")[0] not in {"Init","Mathlib","Lean","Std","Batteries","Aesop","FormalConjectures"}: fail("unresolved external import "+k)
        active.remove(name);done.add(name);order.append(name)
    for k in roots: visit(k)
    return order
def fingerprint(name,memo={}):
    if name not in memo:
        info=MOD[name]
        deps=[] if name=="NineTenComplete" else [(j,fingerprint(j)) for j in info["imports"] if j in MOD]
        memo[name]=hbytes(enc([2,MAN["lean_commit"],MAN["mathlib"],MAN["formal"],name,
           MAN["canonical_projection_sha256"].get(name,info["sha256"]),deps,
           MAN["provider"]["release_sha256"] if name=="NineTenComplete" else None]))
    return memo[name]
def objects(name):
    obj=BUILD/local(name)
    return sorted(p for p in obj.parent.glob(obj.name+".*")
                  if p.is_file() and re.fullmatch(r"\.(?:olean(?:\.(?:private|server))?|ilean|ir(?:\.sig)?)",p.name[len(obj.name):]))
def cert_record(name,code,log,cmd,t0):
    stdout=log.read_text()
    ok,reports,bad=audit(name,stdout)
    files={str(p.relative_to(BUILD)):sha(p) for p in objects(name)}
    expected=local(name).with_suffix(".olean").as_posix()
    passed=code==0 and ok and expected in files
    row={"module":name,"source":MOD[name],"compiled_source_sha256":sha(source(name)),
         "fingerprint":fingerprint(name),"status":"passed" if passed else "failed",
         "command":cmd,"cwd":str(BUILD),"source_commit":MOD[name]["ref"],
         "exit":code,"elapsed_seconds":round(time.monotonic()-t0,3),
         "stdout":stdout,"reported_axioms":reports,"unapproved_axioms":bad,"objects":files}
    writej(record_path(name),row);return row
def cached(name):
    cp=CP/"records"/(name+".json")
    if not cp.exists(): return False
    row=json.loads(cp.read_text())
    if row.get("status")!="passed" or row.get("fingerprint")!=fingerprint(name): return False
    if row.get("compiled_source_sha256")!=sha(source(name)) or not audit(name,row["stdout"])[0]:return False
    if not row.get("objects") or local(name).with_suffix(".olean").as_posix() not in row["objects"]: return False
    for key,digest in row["objects"].items():
        path=PurePosixPath(key)
        if path.is_absolute() or ".." in path.parts or not key.startswith(local(name).as_posix()+"."): return False
        p=CP/"objects"/path
        if not p.is_file() or sha(p)!=digest: return False
    for key in row["objects"]:
        dest=BUILD/key;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(CP/"objects"/key,dest)
    row["restored_from_checkpoint"]=True
    writej(record_path(name),row);(LOG/(name+".log")).write_text(row["stdout"])
    return True
def compile_one(name):
    if record(name) is not None: return
    if name=="NineTenComplete":return
    blocked=[k for k in MOD[name]["imports"] if k in MOD and (record(k) or {}).get("status")!="passed"]
    if blocked:
        writej(record_path(name),{"module":name,"status":"blocked","dependencies":blocked})
        print("BLOCKED",name,blocked,flush=True);return
    if cached(name):
        print("VERIFIED CHECKPOINT",name,flush=True);return
    relative=local(name); out=relative.with_suffix(".olean")
    (BUILD/out).parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source(name),BUILD/relative.with_suffix(".lean"))
    env=os.environ.copy()
    extra=json.loads((DATA/"provider-paths.json").read_text()) if (DATA/"provider-paths.json").is_file() else []
    env["LEAN_PATH"]=os.pathsep.join([str(BUILD),*extra,env["LEAN_PATH"]])
    cmd=["lean","-j1","-o",str(out),str(relative.with_suffix(".lean"))]
    log=LOG/(name+".log");t0=time.monotonic()
    print("CHECK",name,MOD[name]["sha256"]," ".join(cmd),flush=True)
    with log.open("w") as fh:
        proc=subprocess.run(cmd,cwd=BUILD,env=env,stdout=fh,stderr=subprocess.STDOUT)
    result=cert_record(name,proc.returncode,log,cmd,t0)
    print(result["stdout"],end="",flush=True);print(result["status"].upper(),name,proc.returncode,flush=True)
def check(scope):
    for name in order_for(SCOPES[scope]): compile_one(name)
def checkpoint():
    for path in STATE.glob("*.json"):
        r=json.loads(path.read_text())
        if r["status"]!="passed" or r["module"]=="NineTenComplete":continue
        for key in r["objects"]:
            dest=CP/"objects"/key;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(BUILD/key,dest)
        dest=CP/"records"/path.name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    print("Durable verified-module checkpoint candidates:",len(list((CP/"records").glob("*.json"))),flush=True)
def providers():
    release=PKT/"certificates/nine-ten-checked-release.json"
    if sha(release)!=MAN["provider"]["release_sha256"]:fail("release manifest mismatch")
    sys.path.insert(0,str(PKT/"certificates"))
    from assemble_nine_ten import main
    t0=time.monotonic()
    imports=main(release,PROV,PKT)
    writej(DATA/"provider-paths.json",[str(x) for x in imports])
    name="NineTenComplete"
    if sha(PROV/(name+".lean"))!=MOD[name]["sha256"]:fail("release theorem source mismatch")
    for f in PROV.glob(name+".*"):
        if ".olean" in f.name or ".ir" in f.name:shutil.copy2(f,BUILD/f.name)
    log=LOG/(name+".log");shutil.copy2(PROV/(name+".log"),log)
    row=cert_record(name,0,log,["lean","-j1","-o",name+".olean",name+".lean"],t0)
    row["cwd"]=str(PROV);row["original_providers"]=MAN["provider"]["artifacts"]
    writej(record_path(name),row)
    if row["status"]!="passed":fail("release theorem audit")
def type_check():
    if (record(MAN["endpoint"]) or {}).get("status")!="passed":
        return {"status":"blocked","reason":"direct endpoint has not passed"}
    path=HERE/MAN["type_audit"]["file"]
    if sha(path)!=MAN["type_audit"]["sha256"] or BANNED.search(filtered(path.read_text())): fail("unexpected type audit source")
    shutil.copy2(path,BUILD/path.name)
    env=os.environ.copy()
    extra=json.loads((DATA/"provider-paths.json").read_text())
    env["LEAN_PATH"]=os.pathsep.join([str(BUILD),*extra,env["LEAN_PATH"]])
    cmd=["lean","-j1","-o","EndpointTypeAudit.olean",path.name]
    log=LOG/"EndpointTypeAudit.log"
    with log.open("w") as fh:
        p=subprocess.run(cmd,cwd=BUILD,env=env,stdout=fh,stderr=subprocess.STDOUT)
    out=log.read_text();print(out,end="",flush=True)
    ok,reports,_=audit(MAN["endpoint"],out)
    return {"status":"passed" if not p.returncode and ok else "failed",
        "sha256":sha(path),"command":cmd,"exit":p.returncode,"cwd":str(BUILD),"stdout":out,"axioms":reports}
def finish():
    typed=type_check()
    results=[record(k) or {"module":k,"status":"not_run"} for k in order_for([MAN["endpoint"]])]
    success=typed["status"]=="passed" and all(r["status"]=="passed" for r in results)
    verdict={"status":"VERIFIED_COMPLETE" if success else "INCOMPLETE",
      "head":MAN["endpoint_source"],"endpoint":MAN["endpoint"],"independent_type_check":typed,"required_declarations":EXPECTED[MAN["endpoint"]],
      "manifest_sha256":sha(HERE/"manifest.json"),"provenance":json.loads((DATA/"provenance.json").read_text()),
      "passed":[r["module"] for r in results if r["status"]=="passed"],
      "direct_failed":[r["module"] for r in results if r["status"]=="failed"],
      "blocked":[r for r in results if r["status"] not in {"passed","failed"}]}
    writej(DATA/"verdict.json",verdict)
    print("FINAL",verdict["status"],len(verdict["passed"]),"of",len(results),"direct failures",verdict["direct_failed"],flush=True)
    return 0 if success else 1
if __name__=="__main__":
    task=sys.argv[1]
    if task=="prepare":prepare()
    elif task=="providers":providers()
    elif task=="checkpoint":checkpoint()
    elif task=="finish":sys.exit(finish())
    elif task in SCOPES:check(task)
    else:fail(task)
