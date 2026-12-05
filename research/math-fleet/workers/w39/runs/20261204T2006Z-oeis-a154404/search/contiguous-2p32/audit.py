"""Verify shard coverage and a direct trial-prime sample; aggregate the exact contiguous interval."""
import base64
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import random
import sys

START=50_000_000_000_001
SHARD=2**29
CHUNK=2**22
HERE=Path(__file__).resolve().parent
def demand(test,message):
    if not test:raise ValueError(message)
def write(path,obj):path.write_text(json.dumps(obj,indent=2)+"\n")
def read(path):return json.loads(path.read_bytes())
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def immutable(path):
    b=path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def sources():
    fallback=HERE.parent/"milestone-ap-union/bulk_witness.cpp"
    demand(immutable(fallback)=="b8225b555bc8853041ab137a32f34fb777e925dc","altered frozen fallback")
    return {p.name:immutable(p) for p in [HERE/"primary.cpp",HERE/"independent.cpp",HERE/"audit.py",fallback]}

def bounds(i):
    demand(0<=i<8,"shard index")
    lo=START+i*SHARD
    return lo,lo+SHARD-1

def terms(hi):
    fs=[]
    a,b=1,2
    for s in range(2,1000):
        if a>hi:break
        fs.append((s,a));a,b=b,a+b
    cs=[]
    for t in range(1,1000):
        y=math.comb(2*t,t)//(t+1)
        if y>hi:break
        cs.append((t,y))
    lookup={}
    for s,f in fs:
        for t,c in cs:
            if f+c<=hi:lookup.setdefault(f+c,(s,t))
    return lookup

def prime_table(n):
    a=bytearray(b"\1")*(n+1);a[:2]=b"\0\0"
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i in range(2,n+1) if a[i]]

def samples(lo,hi,zeros):
    primes=prime_table(math.isqrt(hi))
    shifts=terms(hi-3)
    rng=random.Random(lo+1706)
    points=sorted({lo,hi,*[rng.randrange(lo,hi+1) for _ in range(14)]})
    checked=[]
    for n in points:
        cand=list(shifts)
        rng.shuffle(cand)
        witness=None
        for x in cand:
            z=n-x
            if z<3 or z%2==0:continue
            # Actual trial division through sqrt(z), including every prime, is independent of MR.
            composite=False
            for q in primes:
                if q*q>z:break
                if z%q==0:
                    composite=True;break
            if not composite:
                s,t=shifts[x];witness=[s,t,z];break
        demand((witness is None)==(n in zeros),"direct trial sample disagrees")
        checked.append(dict(n=n,witness_s_t_prime=witness))
    return checked

def emit(label,paths,root):
    data={str(p.relative_to(root)):p.read_text() for p in sorted(paths)}
    raw=json.dumps(data,separators=(",",":")).encode()
    packed=gzip.compress(raw,mtime=0)
    s=base64.b64encode(packed).decode()
    parts=[s[i:i+3000] for i in range(0,len(s),3000)]
    tag=dict(label=label,files=list(data),chunks=len(parts),raw_bytes=len(raw),gzip_bytes=len(packed),
             raw_sha256=hashlib.sha256(raw).hexdigest(),gzip_sha256=hashlib.sha256(packed).hexdigest())
    print("CONTIG_EVIDENCE="+json.dumps(tag),flush=True)
    for i,part in enumerate(parts):print(f"CONTIG_DATA[{label}][{i}/{len(parts)}]={part}",flush=True)

def audit(i,directory):
    lo,hi=bounds(i)
    p=directory/"primary.jsonl";other=directory/"independent.json"
    lines=[json.loads(x) for x in p.read_text().splitlines()]
    demand(len(lines)==SHARD//CHUNK+1,"missing primary chunks")
    zero=[];small=fallback=0
    for j,r in enumerate(lines[:-1]):
        left=lo+j*CHUNK
        demand((r["chunk"],r["lo"],r["hi"],r["total"])==(j,left,left+CHUNK-1,CHUNK),"chunk gap/overlap")
        demand(r["small_witnessed"]+r["fallback_tested"]==CHUNK and
               r["fallback_witnessed"]+len(r["zeros"])==r["fallback_tested"],"incomplete classification")
        demand(r["prime_sieve_lo"]==left-2**20 and r["prime_sieve_hi"]==r["hi"],"wrong prime-mask region")
        demand(all(len(r[k])==64 and all(ch in "0123456789abcdef" for ch in r[k]) for k in
                   ("sieved_prime_mask_sha256","small_offset_histogram_sha256","after_small_mask_sha256","fallback_pairs_sha256")),"invalid digest")
        demand(r["zeros"]==sorted(set(r["zeros"])) and all(left<=n<=r["hi"] for n in r["zeros"]),"invalid zeros")
        zero.extend(r["zeros"]);small+=r["small_witnessed"];fallback+=r["fallback_witnessed"]
    a=lines[-1];b=read(other)
    demand(a["summary"] and a["chunks"]==128 and a["small_offset_count"]==365, "primary summary")
    for r in (a,b):
        demand((r["lo"],r["hi"],r["total"],r["represented"],r["zeros"])==
               (lo,hi,SHARD,SHARD-len(zero),zero),"primary/independent full methods disagree")
    demand(a["small_witnessed"]==small and a["fallback_witnessed"]==fallback and small+fallback+len(zero)==SHARD,"total")
    if zero:
        allterms=terms(hi-3)
        for n in zero:
            c=read(directory/f"zero-{n}.json")
            demand(c["n"]==n and [r[0] for r in c["rows"]]==sorted(x for x in allterms if x<=n-3),"incomplete zero certificate")
            for x,z,q in c["rows"]:
                demand(z==n-x and 1<q<z and z%q==0,"invalid compositeness witness")
    result=dict(shard=i,lo=lo,hi=hi,total=SHARD,represented=SHARD-len(zero),zeros=zero,
                primary_small_witnessed=small,primary_full_fallback_witnessed=fallback,
                raw_primary_sha256=digest(p),raw_independent_sha256=digest(other),
                independently_trial_divided_samples=samples(lo,hi,set(zero)),source_blobs=sources())
    write(directory/"audited.json",result)
    emit(f"shard-{i}",[x for x in directory.rglob("*") if x.is_file()],directory)
    print("CONTIG_SHARD="+json.dumps({k:v for k,v in result.items() if k!="independently_trial_divided_samples"}),flush=True)

def combine(directory):
    reports=[read(directory/f"shard-{i}"/"audited.json") for i in range(8)]
    cursor=START;represented=small=fallback=0;zeros=[]
    for i,r in enumerate(reports):
        lo,hi=bounds(i)
        demand(r["shard"]==i and r["lo"]==cursor==lo and r["hi"]==hi and r["total"]==SHARD and
               r["represented"]+len(r["zeros"])==SHARD and r["source_blobs"]==sources(),"shard gap, overlap, or provenance")
        base=directory/f"shard-{i}"
        demand(digest(base/"primary.jsonl")==r["raw_primary_sha256"] and
               digest(base/"independent.json")==r["raw_independent_sha256"],"downloaded evidence changed")
        cursor=hi+1;represented+=r["represented"];small+=r["primary_small_witnessed"]
        fallback+=r["primary_full_fallback_witnessed"];zeros.extend(r["zeros"])
    demand(cursor-START==2**32==represented+len(zeros) and represented==small+fallback,"contiguous proof")
    result=dict(execution_commit=os.getenv("GITHUB_SHA"),lo=START,hi=cursor-1,total=2**32,
                represented=represented,zeros=zeros,shards=8,primary_chunks=8*128,
                primary_small_offset_witnesses=small,primary_full_fallback_witnesses=fallback,
                scope="Every integer in the displayed inclusive interval was classified by two independent complete methods.",
                statement="An odd prime p>2 plus F_s+C_t with s>=2 and t>=1.",
                global_statement_established=False,source_blobs=sources(),
                shards_sha256=[digest(directory/f"shard-{i}"/"audited.json") for i in range(8)])
    write(directory/"receipt.json",result)
    emit("overall",[directory/"receipt.json"],directory)
    print("CONTIG_FINAL="+json.dumps(result,separators=(",",":")),flush=True)

if __name__=="__main__":
    if sys.argv[1]=="bounds":
        sources();lo,hi=bounds(int(sys.argv[2]));print(f"LO={lo}\nHI={hi}")
    elif sys.argv[1]=="shard":
        audit(int(sys.argv[2]),Path(sys.argv[3]).resolve())
    elif sys.argv[1]=="combine":
        combine(Path(sys.argv[2]).resolve())
    else:raise ValueError("expected bounds, shard, or combine")
