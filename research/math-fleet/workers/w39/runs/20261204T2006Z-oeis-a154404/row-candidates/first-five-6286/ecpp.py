"""Decide the least positive member of the 6,286-bit first-five class if evidence completes."""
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

ROOT, OUT = (Path(x).resolve() for x in sys.argv[1:])
OUT.mkdir(parents=True, exist_ok=True)
PACKET = ROOT / "theory/joint-row-covers/five-shifts/factored"
PREVIOUS = ROOT / "row-candidates/ecpp.py"
def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

if blob(PREVIOUS) != "be02103e0903e337b65a199ec55cb3d33ea1fee8":
    raise ValueError("unexpected independent PARI helpers")
spec = importlib.util.spec_from_file_location("prior_pari", PREVIOUS)
gp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gp)
gp.DEADLINE = time.monotonic()+51*60
require = gp.require
record = dict(id="factored-first-five-6286", execution_commit=os.getenv("GITHUB_SHA"))

def stage(name):
    gp.write_status(OUT, record, name)

def crt():
    cf, rf = PACKET/"positive.json", PACKET/"positive-receipt.json"
    require(blob(cf)=="e609428ed101cae43f3ca0b56fc749f641ba6282" and
            blob(rf)=="e27e7342b08529f9375a7b7cf64ee08f6739b904", "wrong frozen target")
    c, old = json.loads(cf.read_bytes()), json.loads(rf.read_bytes())
    coords=[(int(q),int(a)) for q,a in c["base"]["residues"]]
    coords.extend((int(w["modulus"]),int(w["residue"])) for w in c["rules"])
    r,m=1,2
    require(len(coords)==125 and c["base"]["parity"]==old["parity"]==1 and
            c["base"]["shifts"]==old["shifts"]==[1,2,5,14,42], "wrong class")
    for q,a in coords:
        require(q>1 and 0<=a<q and math.gcd(q,m)==1, "invalid CRT coordinate")
        r+=m*(((a-r)*pow(m,-1,q))%q)
        m*=q
    require((r,m)==(int(old["target_decimal"]),int(old["modulus_decimal"])) and
            0<r<m and r.bit_length()==m.bit_length()==6286, "CRT reconstruction failed")
    return r,m

def catalans(n):
    t,c=1,1
    while c<n:
        yield t,c
        c=c*2*(2*t+1)//(t+2)
        t+=1

def search(n,m,terms,screened):
    batch=[]
    checked=visits=0
    deadline=time.monotonic()+7*60
    for t,c in catalans(n):
        if c in screened:
            continue
        for s,f in reversed(terms):
            visits+=1
            if visits%128==0:
                gp.seconds(deadline)
            p=n-c-f
            if p<=2 or p%2==0:
                continue
            if 1<math.gcd(p,gp.PRIMORIAL)<p or 1<math.gcd(p,m)<p:
                continue
            batch.append((s,t,p))
            if len(batch)==24:
                hit,delta=gp.probe_batch(OUT,batch,deadline)
                checked+=delta
                if hit:
                    return hit,visits,checked
                batch=[]
    if batch:
        hit,delta=gp.probe_batch(OUT,batch,deadline)
        checked+=delta
        if hit:
            return hit,visits,checked
    return None,visits,checked

def certify(p):
    require(not (OUT/"certificate.gp").exists(),"certificate path already occupied")
    base=f"n={p};\n"
    binding='(type(c)=="t_VEC" && #c>0 && c[1][1]==n)'
    create=base+'c=primecert(n);\nif('+binding+',write("certificate.gp",c);print("ECPP_CREATED"));'
    lines=gp.gp(OUT,create,time.monotonic()+40*60,"construct.log")
    require("ECPP_CREATED" in lines,"no ECPP certificate binding to requested residual")
    stage("certificate_constructed")
    verify=base+'c=read("certificate.gp");\nif('+binding+' && primecertisvalid(c),print("ECPP_VERIFIED"));'
    lines=gp.gp(OUT,verify,time.monotonic()+4*60,"validate.log")
    require("ECPP_VERIFIED" in lines,"fresh GP process rejected ECPP certificate")
    raw=(OUT/"certificate.gp").read_bytes()
    packed=gzip.compress(raw,mtime=0)
    (OUT/"certificate.gp.gz").write_bytes(packed)
    encoded=base64.b64encode(packed).decode("ascii")
    chunks=[encoded[i:i+3000] for i in range(0,len(encoded),3000)]
    record.update(certificate_sha256=hashlib.sha256(raw).hexdigest(),
                  compressed_sha256=hashlib.sha256(packed).hexdigest(),
                  raw_bytes=len(raw),compressed_bytes=len(packed),chunks=len(chunks))
    stage("odd_prime_representation_certified")
    for i,chunk in enumerate(chunks):
        print(f"ROW_CERT[{record['id']}][{i}/{len(chunks)}]={chunk}",flush=True)

def strong_composite(z,a):
    if math.gcd(z,a)!=1:
        return 1<math.gcd(z,a)<z
    h,d=0,z-1
    while d%2==0:
        h,d=h+1,d//2
    v=pow(a,d,z)
    if v in (1,z-1):
        return False
    for _ in range(h-1):
        v=v*v%z
        if v==z-1:
            return False
    return True

def negative(n,m,terms):
    # Invoked only after complete exhaustion without a probable-prime hit.
    # Every admissible odd residual receives a proper-divisor or strong-test witness.
    certpath=OUT/"exhaustive-composite-codes.gz"
    bases=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
    tested=0
    with gzip.open(certpath,"wb") as dst:
        for t,c in catalans(n):
            buf=bytearray()
            for s,f in terms:
                z=n-c-f
                if z<=2:
                    break
                if z%2==0:
                    continue
                if tested%64==0:
                    gp.seconds(gp.DEADLINE)
                if 1<math.gcd(z,m)<z:
                    code=0
                elif 1<math.gcd(z,gp.PRIMORIAL)<z:
                    code=1
                else:
                    code=next((i+2 for i,a in enumerate(bases) if strong_composite(z,a)),None)
                    require(code is not None, f"unresolved admissible residual at s={s}, t={t}")
                buf.append(code)
                tested+=1
            dst.write(buf)
    record.update(eligible_positive_odd_residuals=tested,code_file=certpath.name,
                  traversal="increasing t then increasing s, skipping residuals <=2 or even",
                  code_definition={"0":"proper gcd with CRT modulus","1":"proper gcd with primorial through 1000",
                                   "2_and_up":"strong compositeness witness using bases[code-2]"},
                  bases=bases,certificate_gzip_sha256=hashlib.sha256(certpath.read_bytes()).hexdigest())
    stage("every_eligible_residual_certified_composite")

def main():
    n,m=crt()
    record.update(target_decimal=str(n),modulus_decimal=str(m),target_bits=n.bit_length(),
                  pari=subprocess.check_output(["gp","--version"],stderr=subprocess.STDOUT,text=True).strip())
    stage("least_positive_crt_member_checked")
    terms=list(gp.fibonacci_terms(n))
    rows=gp.checked_shifts(n,m,terms,[1,2,5,14,42])
    record.update(screened_positive_odd_residuals=rows,max_fibonacci_index=terms[-1][0])
    stage("five_screened_rows_rechecked_by_proper_gcd")
    hit,visited,checked=search(n,m,terms,{1,2,5,14,42})
    record.update(visited_unscreened_pairs=visited,pari_probe_residuals=checked)
    if hit is None:
        stage("probe_exhausted_without_hit")
        negative(n,m,terms)
        return
    s,t,p=hit
    f,c=gp.fib_pair(s)[0],math.comb(2*t,t)//(t+1)
    require(n==p+f+c and 2<=s<=n+1 and 1<=t<=n and t>=6 and p>2 and p%2==1,"registered identity")
    record.update(s=s,t=t,prime_decimal=str(p),prime_bits=p.bit_length(),
                  fibonacci_decimal=str(f),catalan_decimal=str(c))
    stage("probable_prime_identity_checked")
    certify(p)

if __name__=="__main__":
    try:
        main()
    except (OSError,TimeoutError,ValueError,RuntimeError,subprocess.SubprocessError) as exc:
        record.update(error=str(exc)[:1800],last_stage=record.get("status","unstarted"))
        stage("unresolved")
        raise
