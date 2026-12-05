"""Resume ECPP for an authenticated probable-prime residual. Never repeat the pair search."""
import gzip
import importlib.util
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(20000)
ROOT, OUT=(Path(x).resolve() for x in sys.argv[1:])
HERE=Path(__file__).resolve().parent
SOURCE=HERE/"ecpp.py"
def blob(path):
    import hashlib
    s=path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(s)).encode()+b"\0"+s).hexdigest()
if blob(SOURCE)!="34d691a3206a8ef21f0c4039bc6396a57b9b87c8":raise ValueError("parent checker changed")
spec=importlib.util.spec_from_file_location("zero_four_probe_driver",SOURCE)
driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(driver)
OUT.mkdir(parents=True,exist_ok=True)
DIR=OUT/"proof";DIR.mkdir(exist_ok=True)
MIB=2**20
ORIGINAL_CAP=2000003072
DEADLINE=time.monotonic()+52*60

class GPFailure(RuntimeError):
    def __init__(self,kind,message):
        super().__init__(message)
        self.kind=kind

def integer_file(p):
    try:
        value=p.read_text().strip()
        if value=="max":return None
        z=int(value)
        return z if 0<=z<2**60 else None
    except (OSError,ValueError):
        return None

def cgdirs():
    # Common cgroup-v2 hosts can expose the process path relative to the mount namespace.
    roots=[(Path("/sys/fs/cgroup"),2),(Path("/sys/fs/cgroup/memory"),1)]
    lines=Path("/proc/self/cgroup").read_text().splitlines()
    found={}
    for root,version in roots:
        if not root.is_dir():continue
        candidates=[root]
        for line in lines:
            parts=line.split(":",2)
            if len(parts)!=3:continue
            _,controllers,relative=parts
            if (version==2 and not controllers) or (version==1 and "memory" in controllers.split(",")):
                q=(root/relative.lstrip("/")).resolve()
                if q.is_relative_to(root):
                    candidates.extend([q,*[p for p in q.parents if p.is_relative_to(root)]])
        for q in candidates:
            name="memory.current" if version==2 else "memory.usage_in_bytes"
            if (q/name).exists():found[(str(q),version)]=q
    return [(q,version) for (_,version),q in found.items()]

def capacity():
    info={k:int(v.split()[0])*1024 for k,v in (ln.split(":",1) for ln in Path("/proc/meminfo").read_text().splitlines())
          if k in ("MemTotal","MemAvailable")}
    avail=info["MemAvailable"];groups=[]
    for q,ver in cgdirs():
        current=integer_file(q/("memory.current" if ver==2 else "memory.usage_in_bytes"))
        if current is None:continue
        relevant=("memory.max","memory.high") if ver==2 else ("memory.limit_in_bytes",)
        limits={name:integer_file(q/name) for name in relevant}
        finite=[v for v in limits.values() if v is not None]
        free=max(0,min(finite)-current) if finite else None
        if free is not None:avail=min(avail,free)
        groups.append(dict(path=str(q),version=ver,current=current,limits=limits,available=free))
    # Bound both host free RAM and every finite cgroup ancestor. Reserve >=1.5 GiB
    # and >=25% of the effective availability for GP's non-stack heap, the OS and runner.
    reserve=max(1536*MIB,(avail+3)//4)
    cap=max(0,avail-reserve)//(64*MIB)*(64*MIB)
    if avail-cap<reserve and cap:raise AssertionError("physical reserve")
    return dict(host=info,cgroups=groups,effective_available=avail,reserve_bytes=reserve,stack_max_bytes=cap)

def memory_events():
    out={}
    for q,ver in cgdirs():
        if ver==2:
            try:out[str(q)]={k:int(v) for k,v in (x.split() for x in (q/"memory.events").read_text().splitlines())}
            except OSError:pass
        else:
            counter=integer_file(q/"memory.failcnt")
            if counter is not None:out[str(q)]={"failcnt":counter}
    return out

def run_gp(program,budget,tag,state):
    cap=capacity();before=memory_events()
    detail=dict(stage=tag,memory=cap,before=before)
    state["processes"].append(detail);driver.save(DIR/"receipt.json",state)
    stack=cap["stack_max_bytes"]
    if tag=="checkpoint-0" and stack<=ORIGINAL_CAP:
        raise GPFailure("insufficient_safe_headroom","adaptive headroom cannot improve on the initial 2 GB PARI stack")
    if stack<256*MIB:
        raise GPFailure("insufficient_safe_headroom","less than 256 MiB of safe PARI stack capacity")
    time_limit=min(budget,DEADLINE-time.monotonic())
    if time_limit<3:raise GPFailure("time_budget","no remaining process budget")
    program=f"default(parisizemax,{stack});\ndefault(nbthreads,1);\n"+program+"\nquit\n"
    start=time.monotonic()
    command=["gp","-q","-f","-s","128M"]
    # Run GP directly: subprocess.run kills this precise process on a timeout.
    log=""
    try:
        proc=subprocess.run(command,cwd=DIR,input=program,text=True,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,timeout=time_limit)
        log=proc.stdout;rc=proc.returncode
    except subprocess.TimeoutExpired as exc:
        log=(exc.stdout.decode(errors="replace") if isinstance(exc.stdout,bytes) else exc.stdout) or ""
        rc=None
    after=memory_events()
    detail.update(elapsed_seconds=round(time.monotonic()-start,3),returncode=rc,after=after,
                  children_peak_rss_kib_so_far=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (DIR/(tag+".log")).write_text(log)
    driver.save(DIR/"receipt.json",state)
    lower=log.lower()
    oom=any(after.get(p,{}).get(k,0)>v for p,stats in before.items() for k,v in stats.items() if k in ("oom","oom_kill"))
    errors=[x for x in log.splitlines() if "***" in x and "Warning:" not in x]
    if oom:raise GPFailure("cgroup_oom_event","kernel cgroup OOM counter increased")
    if rc is None:raise GPFailure("time_budget","GP exceeded its bounded checkpoint time")
    if "pari stack overflows" in lower:raise GPFailure("pari_stack_limit","PARI reached its configured stack ceiling")
    if any(x in lower for x in ("cannot allocate memory","out of memory","malloc failed","memory allocation","cannot allocate")):
        raise GPFailure("allocation_failure","GP reported a system memory allocation failure")
    if rc in (-signal.SIGKILL,128+signal.SIGKILL):raise GPFailure("killed_without_oom_counter","GP received SIGKILL without a confirmed local cgroup OOM increment")
    if rc!=0 or errors:raise GPFailure("gp_error",str(rc)+" "+log[-750:])
    return log.splitlines()

def main():
    first=HERE/"initial/probe.json";old=HERE/"initial/proof.json"
    driver.require(blob(first)=="2ffed0bda518e366a5dd7741df59f1dc403dd4f9" and
                   blob(old)=="65093d2c085b96c76f16258cb87a41a7a16a8f73","saved initial receipts changed")
    w=json.loads(first.read_bytes());prior=json.loads(old.read_bytes())
    n,m=driver.target()
    driver.require(w["status"]=="registered_identity_with_probable_prime_only" and prior["checkpoints"]==[] and
                   w["target_decimal"]==str(n) and w["modulus_decimal"]==str(m),"wrong saved residual")
    p=driver.identity(n,w)
    driver.require(str(p)==prior["root_decimal"] and (w["s"],w["t"])==(25170,5),"probe binding")
    state=dict(status="probable_identity_only",probe_blob=blob(first),initial_proof_blob=blob(old),
               residual_decimal=str(p),residual_bits=p.bit_length(),target_bits=n.bit_length(),
               s=w["s"],t=w["t"],previous_stack_max_bytes=ORIGINAL_CAP,processes=[],checkpoints=[])
    driver.save(DIR/"receipt.json",state)
    prefix=f"n={p};\n";leaf=p.bit_length()
    try:
        for i,bits in enumerate([leaf-64,leaf-256,leaf-1024,leaf-4096,leaf//2,0]):
            if bits and leaf<=bits:continue
            available=DEADLINE-time.monotonic()-170
            if available<5:raise GPFailure("time_budget","validation reserve reached")
            # Every success persists before another process resumes the same partial chain.
            base='read("partial.gp")' if state["checkpoints"] else 'n'
            call=f"primecert({base},,{bits})" if bits else f"primecert({base})"
            nextfile=DIR/"next.gp"
            if nextfile.exists():nextfile.unlink()
            cmd=(prefix+'c='+call+';\nif(type(c)=="t_VEC" && #c>0 && c[1][1]==n,'
                 'z=c[#c];q=(z[1]+1-z[2])/z[3];write("next.gp",c);'
                 'print("LEAF=",logint(q,2)+1);print("ROWS=",#c));')
            lines=run_gp(cmd,min(18*60,available) if not state["checkpoints"] else available,f"checkpoint-{i}",state)
            leaves=[int(x[5:]) for x in lines if x.startswith("LEAF=")]
            counts=[int(x[5:]) for x in lines if x.startswith("ROWS=")]
            driver.require(len(leaves)==len(counts)==1 and nextfile.exists() and 0<leaves[0]<leaf and
                           (not bits or leaves[0]<=bits),"invalid checkpoint")
            leaf=leaves[0];nextfile.replace(DIR/"partial.gp")
            ck=dict(rows=counts[0],leaf_bits=leaf,requested_max_bits=bits)
            state["checkpoints"].append(ck);state["status"]="partial_chain_only"
            driver.save(DIR/"receipt.json",state);print("RECOVERY_CHECKPOINT="+json.dumps(ck),flush=True)
            if leaf<=64:break
        driver.require(leaf<=64,"large unverified leaf remains")
        cmd=prefix+'c=read("partial.gp");\nif(type(c)=="t_VEC" && #c>0 && c[1][1]==n && primecertisvalid(c),print("RECOVERY_ECPP_VALID"));'
        lines=run_gp(cmd,DEADLINE-time.monotonic(),"validate",state)
        driver.require("RECOVERY_ECPP_VALID" in lines,"fresh GP validation failed")
        state["status"]="registered_prime_representation_certified_minimum_positive_catalan_index_5"
        state["certificate"]=driver.transport("complete",(DIR/"partial.gp").read_bytes(),DIR/"certificate.gp.gz")
    except Exception as exc:
        state["failure_kind"]=getattr(exc,"kind","checker_or_io_error")
        state["reason"]=str(exc)[:1700]
        if (DIR/"partial.gp").exists():
            state["partial_certificate"]=driver.transport("partial",(DIR/"partial.gp").read_bytes(),DIR/"partial.gp.gz")
        driver.save(DIR/"receipt.json",state)
        print("RECOVERY_RESULT="+json.dumps(state,separators=(",",":")),flush=True);raise
    driver.save(DIR/"receipt.json",state);print("RECOVERY_RESULT="+json.dumps(state,separators=(",",":")),flush=True)

if __name__=="__main__":
    main()
