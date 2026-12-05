"""Probe and, within budget, certify the 17,933-bit zero-plus-four representative."""
import base64
import gzip
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

# The fixed representative and some residuals have 5,399 decimal digits.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(20000)
ROOT, OUT = (Path(a).resolve() for a in sys.argv[1:])
OUT.mkdir(parents=True, exist_ok=True)
PACKET=ROOT/"theory/joint-row-covers/five-shifts/factored"
HELPER=ROOT/"row-candidates/ecpp.py"
def blob(path):
    data=path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
if blob(HELPER)!="be02103e0903e337b65a199ec55cb3d33ea1fee8":
    raise ValueError("unexpected frozen GP helper")
spec=importlib.util.spec_from_file_location("validated_pari_helpers",HELPER)
gp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(gp)
require=gp.require

def target():
    cpath=PACKET/"zero-plus-four.json"
    rpath=PACKET/"zero-plus-four-receipt.json"
    require(blob(cpath)=="4ec8f4ba7dacee09ccabf5a65e14acc52782c9ee" and
            blob(rpath)=="d788a5ae4f932c9cc92cd4ac324bbb873e4725dc","frozen identities")
    c,old=json.loads(cpath.read_text()),json.loads(rpath.read_text())
    require(c["base"]["shifts"]==old["shifts"]==[0,1,2,5,14] and
            old["parity"]==c["base"]["parity"]==1 and len(c["base"]["residues"])==74 and
            len(c["rules"])==179,"wrong variant")
    coords=[(int(q),int(a)) for q,a in c["base"]["residues"]]
    coords.extend((int(z["modulus"]),int(z["residue"])) for z in c["rules"])
    n,m=1,2
    for q,a in coords:
        require(q>1 and 0<=a<q and math.gcd(m,q)==1,"noncoprime CRT coordinate")
        n+=m*(((a-n)*pow(m,-1,q))%q)
        m*=q
    require((m,n)==(int(old["modulus_decimal"]),int(old["target_decimal"])) and
            0<n<m and n.bit_length()==m.bit_length()==17933,"wrong least representative")
    return n,m

def save(path,value):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value,indent=2)+"\n");tmp.replace(path)

def identity(n,w):
    s,t,p=w["s"],w["t"],int(w["residual_decimal"])
    f=gp.fib_pair(s)[0]
    c=math.comb(2*t,t)//(t+1)
    require(2<=s<=n+1 and 5<=t<=n and p>2 and p%2 and p+f+c==n and
            str(f)==w["fibonacci_decimal"] and str(c)==w["catalan_decimal"],"registered identity")
    return p

def prime_product(limit):
    a=bytearray(b"\1")*(limit+1)
    for q in range(2,math.isqrt(limit)+1):
        if a[q]:a[q*q::q]=bytes((limit-q*q)//q+1)
    return math.prod(q for q in range(2,limit+1) if a[q])

def probe():
    path=OUT/"probe";path.mkdir(exist_ok=True)
    n,m=target()
    record=dict(status="least_member_reconstructed",target_decimal=str(n),modulus_decimal=str(m),
                target_bits=n.bit_length(),execution_commit=os.getenv("GITHUB_SHA"),
                frozen_receipt=digest_receipt(),pari=subprocess.check_output(["gp","--version"],text=True,stderr=subprocess.STDOUT).strip())
    save(path/"receipt.json",record)
    terms=list(gp.fibonacci_terms(n))
    record["screened_rows_exact_odd_counts"]=gp.checked_shifts(n,m,terms,[1,2,5,14])
    record["earliest_unscreened_Catalan"]={"t":5,"value":42}
    save(path/"receipt.json",record)
    # Record a probable-prime identity separately before doing any ECPP work.
    ceiling=time.monotonic()+13*60
    small=prime_product(50000)
    batch=[];visited=probes=0
    c,t=42,5
    def inspect(pool):
        nonlocal probes
        hit,tested=gp.probe_batch(path,pool,ceiling)
        probes+=tested
        return hit
    try:
        hit=None
        while c<n and not hit:
            for s,f in reversed(terms):
                visited+=1
                if visited%64==0:gp.seconds(ceiling)
                z=n-c-f
                if z<=2 or z%2==0:continue
                if 1<math.gcd(z,gp.PRIMORIAL)<z or 1<math.gcd(z,m)<z or 1<math.gcd(z,small)<z:continue
                batch.append((s,t,z))
                if len(batch)==8:
                    hit=inspect(batch);batch=[]
                    if hit:break
            c=c*2*(2*t+1)//(t+2);t+=1
        if not hit and batch:hit=inspect(batch)
        require(hit is not None,"no probable-prime hit; no exact determination")
        s,t,p=hit
        record.update(status="registered_identity_with_probable_prime_only",s=s,t=t,
                      residual_decimal=str(p),residual_bits=p.bit_length(),
                      fibonacci_decimal=str(gp.fib_pair(s)[0]),catalan_decimal=str(math.comb(2*t,t)//(t+1)),
                      visited_unscreened_pairs=visited,pari_probe_residuals=probes)
        require(identity(n,record)==p,"identity mismatch")
        save(path/"receipt.json",record)
        print("LARGE_PROBE="+json.dumps(record,separators=(",",":")),flush=True)
    except Exception as exc:
        record.update(status="probe_unresolved",error=str(exc)[:1200],visited_unscreened_pairs=visited,
                      pari_probe_residuals=probes)
        save(path/"receipt.json",record);print("LARGE_PROBE="+json.dumps(record),flush=True);raise

def digest_receipt():
    return "d788a5ae4f932c9cc92cd4ac324bbb873e4725dc"

def transport(label,raw,path):
    packed=gzip.compress(raw,mtime=0);path.write_bytes(packed)
    payload=base64.b64encode(packed).decode("ascii")
    chunks=[payload[i:i+3000] for i in range(0,len(payload),3000)]
    tag=dict(label=label,raw_bytes=len(raw),compressed_bytes=len(packed),
             raw_sha256=hashlib.sha256(raw).hexdigest(),compressed_sha256=hashlib.sha256(packed).hexdigest(),chunks=len(chunks))
    print("LARGE_TRANSPORT="+json.dumps(tag),flush=True)
    for i,x in enumerate(chunks):print(f"LARGE_DATA[{label}][{i}/{len(chunks)}]={x}",flush=True)
    return tag

def certify():
    path=OUT/"proof";path.mkdir(exist_ok=True)
    w=json.loads((OUT/"probe/receipt.json").read_bytes());n,m=target()
    require(w["status"]=="registered_identity_with_probable_prime_only" and
            w["target_decimal"]==str(n) and w["modulus_decimal"]==str(m),"wrong probe receipt")
    p=identity(n,w)
    rec=dict(status="probable_identity_only",root_decimal=str(p),s=w["s"],t=w["t"],
             target_bits=n.bit_length(),residual_bits=p.bit_length(),checkpoints=[])
    save(path/"receipt.json",rec)
    prefix=f"n={p};\n"
    deadline=time.monotonic()+43*60
    gp.DEADLINE=deadline
    # A small first partial separates the cost of finding a useful first curve.
    # Larger partials are resumed in fresh GP processes, never interpreted as full proofs.
    targets=[p.bit_length()-64,p.bit_length()-256,p.bit_length()-1024,p.bit_length()-4096,p.bit_length()//2,0]
    leaf_bits=p.bit_length()
    failure=None
    try:
        for i,bits in enumerate(targets):
            if bits and leaf_bits<=bits:continue
            remaining=deadline-time.monotonic()-150
            require(remaining>=15,"reserved validation time reached")
            limit=min(9*60 if not rec["checkpoints"] else remaining,remaining)
            start=time.monotonic()
            base='read("partial.gp")' if rec["checkpoints"] else 'n'
            call=f"primecert({base},,{bits})" if bits else f"primecert({base})"
            pending=path/"next.gp"
            if pending.exists():pending.unlink()
            script=(prefix+'c='+call+';\nif(type(c)=="t_VEC" && #c>0 && c[1][1]==n,'
                    'z=c[#c];q=(z[1]+1-z[2])/z[3];write("next.gp",c);'
                    'print("LEAF=",logint(q,2)+1);print("ROWS=",#c));')
            lines=gp.gp(path,script,start+limit,f"checkpoint-{i}.log")
            bits_rows=[int(v[5:]) for v in lines if v.startswith("LEAF=")]
            rows=[int(v[5:]) for v in lines if v.startswith("ROWS=")]
            require(len(bits_rows)==len(rows)==1 and pending.is_file(),"missing checkpoint")
            new=bits_rows[0]
            require(0<new<leaf_bits and (not bits or new<=bits),"checkpoint failed to decrease")
            pending.replace(path/"partial.gp");leaf_bits=new
            rec["checkpoints"].append(dict(rows=rows[0],leaf_bits=new,requested_max_bits=bits,
                                           seconds=round(time.monotonic()-start,3)))
            rec["status"]="partial_chain_only";save(path/"receipt.json",rec)
            print("LARGE_CHECKPOINT="+json.dumps(rec["checkpoints"][-1]),flush=True)
            if new<=64:break
        require(leaf_bits<=64,"uncertified large leaf")
        lines=gp.gp(path,prefix+'c=read("partial.gp");\nif(type(c)=="t_VEC" && #c>0 && c[1][1]==n && primecertisvalid(c),print("LARGE_ECPP_VALID"));',
                    deadline,"validate.log")
        require("LARGE_ECPP_VALID" in lines,"fresh GP verifier rejected chain")
        rec["status"]="registered_odd_prime_representation_certified"
        rec["certificate"]=transport("complete",(path/"partial.gp").read_bytes(),path/"certificate.gp.gz")
    except (OSError,RuntimeError,ValueError,TimeoutError,subprocess.SubprocessError) as exc:
        rec["error"]=str(exc)[:1600];failure=exc
        if (path/"partial.gp").is_file():
            rec["partial_certificate"]=transport("partial",(path/"partial.gp").read_bytes(),path/"partial.gp.gz")
    save(path/"receipt.json",rec)
    print("LARGE_PROOF="+json.dumps(rec,separators=(",",":")),flush=True)
    if failure:raise RuntimeError("bounded ECPP unresolved; probe and partial proof retained") from failure

if __name__=="__main__":
    {"probe":probe,"certify":certify}[os.environ["LARGE_PHASE"]]()
