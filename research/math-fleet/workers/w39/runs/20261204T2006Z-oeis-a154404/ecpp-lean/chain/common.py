"""Pinned ECPP build helpers. Invoked inside lake env in the formal project."""
import hashlib, json, os, re, shutil, subprocess, time
from pathlib import Path

def sha(data): return hashlib.sha256(data).hexdigest()
def digest(path): return sha(Path(path).read_bytes())
def write_json(path,value):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix(path.suffix+".tmp")
    tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n"); tmp.replace(path)
def read(path): return json.loads(Path(path).read_text())
def relname(module):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*",module): raise ValueError("invalid module name")
    return Path(*module.split("."))
def module_path(base,module,suffix): return (Path(base)/relname(module)).with_suffix(suffix)
def copy(src,dst):
    dst=Path(dst); dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,dst)
def rows(src):
    raw=Path(src).read_bytes()
    if hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!="ac6b376d456d0fad240121676befa32ddb8c8e3b":
        raise ValueError("wrong normalized affine Git blob")
    data=json.loads(raw)["rows"]
    if len(data)!=208 or [r["row"] for r in data]!=list(range(1,209)): raise ValueError("row order")
    if any(a["q"]!=b["n"] for a,b in zip(data,data[1:])): raise ValueError("broken scalar links")
    if any(int(r["q"])>=int(r["n"]) for r in data): raise ValueError("nondescending chain")
    if data[-1]["q"]!="26399286116587": raise ValueError("terminal differs")
    return data
def plan(data):
    # Startup and arithmetic cost proxy, in units calibrated on the largest row.
    tasks=[]
    for r in data[1:-1]:
        n,q=int(r["n"]),int(r["q"]); b=n.bit_length(); k=q.bit_length(); ops=k+q.bit_count()-3
        structural=9+3*((k+767)//768)
        arithmetic=100*ops*(b**2)/(9403*6286**2)
        tasks.append((structural+arithmetic,r["row"]))
    total=[0.0]*8; partitions=[[] for _ in total]
    for cost,i in sorted(tasks,reverse=True):
        slot=min(range(8),key=lambda j:(total[j],j))
        total[slot]+=cost; partitions[slot].append(i)
    return [sorted(part,reverse=True) for part in partitions]
def core_id(packet):
    packet=Path(packet)
    files=["ElementaryECPP.lean","ComputedTrace.lean","segment-benchmark/VerifiedSegment.lean","full-head/SegmentCore.lean"]
    return sha(("Lean4.33.1|Mathlib-0df444a360eaa60ab8c11dca51a86af692955474|"+"|".join(digest(packet/f) for f in files)).encode())
def audit(raw,names):
    report={}
    for n in names:
        dep=re.findall("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",raw)
        no=re.findall("'"+re.escape(n)+r"' does not depend on any axioms",raw)
        if len(dep)+len(no)!=1: raise ValueError("missing/duplicate axiom report "+n)
        ax=sorted(x.strip() for x in dep[0].split(",") if x.strip()) if dep else []
        if set(ax)-{"propext","Classical.choice","Quot.sound"}: raise ValueError(f"{n}: unapproved axioms {ax}")
        report[n]=ax
    return report
def compile_module(module,src,out,names,dependency_key,allow_reuse=True,seconds=150):
    # All code/snapshots are content-addressed; current run receipt records reuse.
    src,out=Path(src),Path(out); out.mkdir(parents=True,exist_ok=True)
    source_sha=digest(src); olean=module_path(out,module,".olean")
    result=module_path(out,module,".receipt.json"); log=module_path(out,module,".log")
    local_src=module_path(".",module,".lean"); local_bin=module_path(".",module,".olean")
    if src.resolve()!=local_src.resolve(): copy(src,local_src)
    if allow_reuse and result.is_file() and olean.is_file() and log.is_file():
        old=read(result)
        if (old.get("module")==module and old.get("source_sha256")==source_sha and old.get("dependency_key")==dependency_key
            and old.get("passed") is True and old.get("olean_sha256")==digest(olean)
            and old.get("log_sha256")==digest(log) and old.get("axioms")==audit(log.read_text(),names)):
            copy(olean,local_bin)
            print("REUSE",module,old["olean_sha256"],flush=True)
            return old
    result.unlink(missing_ok=True); olean.unlink(missing_ok=True)
    env={**os.environ,"LEAN_PATH":str(Path.cwd())+os.pathsep+os.environ.get("LEAN_PATH","")}
    tm=module_path(out,module,".time"); tm.parent.mkdir(parents=True,exist_ok=True)
    cmd=["/usr/bin/time","-o",str(tm.resolve()),"-f","elapsed_seconds=%e user_seconds=%U sys_seconds=%S max_rss_kib=%M","timeout","--kill-after=8s",str(seconds)+"s","lean","-o",str(local_bin),str(local_src)]
    p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log.parent.mkdir(parents=True,exist_ok=True); log.write_bytes(p.stdout)
    text=p.stdout.decode(errors="replace")
    if p.returncode!=0:
        print("FAIL",module,p.returncode,text[-12000:],flush=True); raise RuntimeError("Lean "+module)
    report=audit(text,names)
    copy(local_bin,olean)
    entry={"module":module,"source_sha256":source_sha,"dependency_key":dependency_key,"olean_sha256":digest(olean),"log_sha256":digest(log),"axioms":report,"passed":True,"time":tm.read_text().strip(),"compiled_run":os.environ.get("GITHUB_RUN_ID","unknown")}
    write_json(result,entry)
    print("OK",module,entry["time"],"axioms",len(report),flush=True)
    return entry
def install_checked(directory,m,source,names,binding):
    d=Path(directory); recfile=module_path(d,m,".receipt.json")
    rec=read(recfile); compiled=module_path(d,m,".olean"); rawlog=module_path(d,m,".log")
    if (rec.get("module")!=m or rec.get("passed") is not True or rec.get("source_sha256")!=digest(source)
        or rec.get("dependency_key")!=binding or rec.get("olean_sha256")!=digest(compiled)
        or rec.get("log_sha256")!=digest(rawlog) or audit(rawlog.read_text(),names)!=rec.get("axioms")):
        raise ValueError("invalid cached or transferred module "+m)
    copy(compiled,module_path(".",m,".olean"))
    return rec
def sig(key, *deps):
    return sha((key+"|"+"|".join(d["olean_sha256"] for d in deps)).encode())
def base_modules(shared,key,all_modules=False):
    shared=Path(shared); src=shared/"sources"; bin=shared/"bin"
    info=read(shared/"shared.json")
    if info["core_id"]!=key or not info["complete"]: raise ValueError("incomplete or incompatible shared build")
    specs=[
      ("ElementaryECPP",["W39ElementaryECPP.prime_order_bound","W39ElementaryECPP.prime_of_reduced_torsion"],[]),
      ("ComputedTrace",["Hex.ECPP.secant_rep","Hex.ECPP.tangent_rep","Hex.ECPP.computedBits_rep","Hex.ECPP.reduced_torsion_of_computedBits"],[]),
      ("VerifiedSegment",["Hex.ECPP.replayBits_rep"],["ComputedTrace"]),("SegmentCore",["W39Segment.advance"],["VerifiedSegment"])]
    if all_modules:
        specs += [("OMAStatements.S_oeis_a154404",[],[]),("RegisteredTarget",["W39Registered.registered_positive_of_prime"],["OMAStatements.S_oeis_a154404"]),
          ("LucasBase",["W39ECPPTerminal.prime26399286116587"],[]),("Terminal208",["W39ECPPTerminal.row208_scalar","W39ECPPTerminal.row208_prime"],["ElementaryECPP","ComputedTrace","LucasBase"]),("HeadStates",[],["SegmentCore"])]
        blocks=[]
        for i in range(25):
            name=f"HeadBlock{i+1:02d}"; blocks.append(name)
            specs.append((name,[f"W39HardRow.ok{j:03d}" for j in range(8*i+1,min(8*i+9,198))],["HeadStates"]))
        specs += [("HeadProof",["W39HardRow.head_prime"],["ElementaryECPP",*blocks])]
    result={}
    for m,names,deps in specs:
        result[m]=install_checked(bin,m,module_path(src,m,".lean"),names,sig(key,*(result[d] for d in deps)))
    return result
def row_signature(row):
    return sha(json.dumps(row,sort_keys=True,separators=(",",":")).encode())
def row_specs(row):
    ix=row["row"]; ident=f"R{ix:03d}"; ns="W39"+ident
    bits=int(row["q"]).bit_length(); count=(bits+31)//32; blocks=[]; specs=[(ident+"Data",[],["SegmentCore"])]
    for j in range((count+23)//24):
        name=ident+f"Block{j+1:02d}"; blocks.append(name)
        specs.append((name,[ns+f".ok{v:03d}" for v in range(j*24+1,min((j+1)*24,count)+1)],[ident+"Data"]))
    specs.append((ident+"Proof",[ns+".row_prime"],["ElementaryECPP",*blocks]))
    return specs
