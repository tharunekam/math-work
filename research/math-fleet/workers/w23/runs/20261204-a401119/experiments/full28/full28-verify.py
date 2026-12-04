#!/usr/bin/env python3
"""Verify D1 witnesses independently of the small-log / CRT search implementation."""
import hashlib,sys
from pathlib import Path
q=1<<14; N=1<<28; A=q-1; B=q+1; M=N-1; KPOLY=16427
def check(v,m):
    if not v: raise ValueError(m)
def gitblob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
def prem(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def pgcd(a,b):
    while b:a,b=b,prem(a,b)
    return a
def kmul(a,b):
    r=0
    while b:
        l=b&-b;r^=a<<(l.bit_length()-1);b-=l
    return prem(r,KPOLY)
def pw(x,e,mul):
    r=1
    for a in bin(e)[2:]:
        r=mul(r,r)
        if a=="1":r=mul(r,x)
    return r
def field(eta,tg,g):
    check(pw(2,q,kmul)==2,"GF14 final")
    for p in (2,7):check(pgcd(pw(2,1<<(14//p),kmul)^2,KPOLY)==1,"GF14 Rabin")
    for p in (3,43,127):check(pw(2,A//p,kmul)!=1,"GF14 generator order")
    tr=0;x=eta
    for _ in range(14):tr^=x;x=kmul(x,x)
    check(tr==1,"reducible quadratic")
    def mul(x,y):
        a,b=x&A,x>>14;c,d=y&A,y>>14;bd=kmul(b,d)
        return (kmul(a,c)^kmul(eta,bd)) | ((kmul(a,d)^kmul(b,c)^bd)<<14)
    check(pw(q,q,mul)==q^1 and mul(q,q)==q^eta,"tower relation")
    check(pw(tg,B,mul)==1 and all(pw(tg,B//p,mul)!=1 for p in (5,29,113)),"torus order")
    check(g==mul(2,tg) and pw(g,M,mul)==1 and all(pw(g,M//p,mul)!=1 for p in (3,5,29,43,113,127)),"full order")
    return mul
def main():
    raw=Path(sys.argv[1]).read_bytes();check(gitblob(raw)=="2e5bc94c42ae2343639d16934484a24847432c65","list pin")
    ds=list(map(int,raw.splitlines()));check(len(ds)==20384 and ds==sorted(set(ds)),"bad list")
    captured=set(); totals=[0,0,0]
    for name in sys.argv[2:]:
        tsv=Path(name).read_bytes();lines=tsv.decode("ascii").splitlines();meta={};rows=[]
        for s in lines:
            if s.startswith("# "):
                k,v=s[2:].split("\t",1);check(k not in meta,"duplicate metadata");meta[k]=v
            elif s.startswith("index\t"):
                check(s=="index\texponent\tstatus\tpairs_checked\toutput\tpair_x\tpair_y\tpair_z","bad header")
            else:
                row=s.split("\t");check(len(row)==8,"bad row");rows.append(row)
        check(meta["schema"]=="A401119-full28-probe-v1" and int(meta["subfield_poly"])==KPOLY,"target mismatch")
        mode=meta["mode"];cnt,idx,limit=map(int,(meta["count"],meta["id"],meta["sample_limit"]))
        check(0<cnt<=len(ds) and 0<=idx<cnt and 0<limit<=2**20,"bad bounds")
        if mode=="benchmark":check(idx==0,"bad id");expected=[(2*j+1)*len(ds)//(2*cnt) for j in range(cnt)]
        elif mode=="shard":expected=list(range(idx,len(ds),cnt))
        else:raise ValueError("bad mode")
        check(len(expected)==int(meta["scheduled"]) and list(map(lambda r:int(r[0]),rows))==expected[:len(rows)],"schedule mismatch")
        mul=field(int(meta["eta"]),int(meta["torus_generator"]),int(meta["product_generator"]))
        rej=partial=total=0
        for k,d,status,num,b,x,y,z in rows:
            k,d,num,b,x,y,z=map(int,(k,d,num,b,x,y,z));check(k not in captured and ds[k]==d and 0<num<=limit,"bad index/sample")
            captured.add(k);total+=num
            if status=="UNRESOLVED_AFTER_SAMPLE":
                check(num==limit and (b,x,y,z)==(0,0,0,0),"bad partial");partial+=1;continue
            six={x,x^1,y,y^1,z,z^1};check(status=="REJECT_VERIFIED" and len(six)==6 and min(six)>=0 and max(six)<N and 0<=b<N,"bad inputs")
            for h in (x,y,z):check(pw(h,d,mul)^pw(h^1,d,mul)==b,"failed full-power replay")
            rej+=1
        missing=len(expected)-len(rows)
        check([len(rows),rej,partial,missing,total]==[int(meta[k]) for k in ("processed","rejected","unresolved_after_sample","unprocessed","pairs_evaluated")],"accounting")
        totals=[x+y for x,y in zip(totals,(rej,partial,missing))]
        print(f"FILE {Path(name).name} git_blob={gitblob(tsv)} rejected={rej} unresolved_after_sample={partial} scheduled_unprocessed={missing}")
    print(f"PASS verified_rejections={totals[0]} full_powers={6*totals[0]} unresolved_after_sample={totals[1]} scheduled_unprocessed={totals[2]} inventory_not_represented={len(ds)-len(captured)}")
    print("Bounded six-point exclusions only; no positive certification or Lean theorem.")
if __name__=="__main__":main()
