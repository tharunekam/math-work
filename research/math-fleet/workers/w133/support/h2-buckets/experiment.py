"""Measure independently verified sound row-bucket filters for H2 RUP recovery."""
from pathlib import Path
from collections import Counter
import argparse,json,sys,time
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from emit_signotope import read_proof
CNF=ROOT/'w134-h2/cert/H2.cnf'
PROOF=ROOT/'w134-h2/probing/core/best-47-247375.lrat.gz'
def matrix(vs,db):
    digits=max(map(len,db)).bit_length()
    occ=[0]*(2*len(vs)); cnt=[0]*digits
    for i,row in enumerate(db):
        b=1<<i
        for l in row: occ[l]|=b
        for k in range(digits):
            if len(row)>>k&1: cnt[k]|=b
    return occ,cnt

def recover(i,db,occ,cnt,allow,choice="max",bound=0):
    c=cnt[:];falsified=0
    def falsify(l):
        nonlocal allow,falsified
        if falsified>>l&1:return
        falsified|=1<<l
        allow&=~occ[l^1]
        borrow=occ[l]
        for k in range(len(c)):
            old=c[k];c[k]^=borrow;borrow&=~old
    for l in db[i]:falsify(l)
    for n in range(len(occ)+1):
        candidates=allow
        for level in c[1:]:candidates&=~level
        conflict=candidates&~c[0]
        if conflict:
            j=conflict.bit_length()-1
            assert j<i and all((falsified>>l)&1 for l in db[j])
            return n+1
        if not candidates:return None
        if choice=="min":
            j=(candidates & -candidates).bit_length()-1
        elif choice=="geom":
            chosen=candidates & ((1<<bound)-1)
            j=(chosen or candidates).bit_length()-1
        elif choice=="learnmin":
            chosen=candidates >> bound
            if chosen: j=bound+(chosen&-chosen).bit_length()-1
            else: j=candidates.bit_length()-1
        else:
            j=candidates.bit_length()-1
        free=[l for l in db[j] if not (falsified>>l)&1]
        assert j<i and len(free)==1
        falsify(free[0]^1)
    raise AssertionError('finite propagation fuel exhausted')

def fullmask(t,buckets,span,n):
    pattern=0
    if span==1:
        pattern=t
    else:
        while t:
            l=t&-t;j=l.bit_length()-1
            pattern |= ((1<<span)-1)<<(j*span)
            t -= l
    p=buckets*span
    rep=((1<<(p*((n+p-1)//p)))-1)//((1<<p)-1)
    return pattern*rep

def flags(h,buckets,span):
    return sum(1<<v for v in {j//span%buckets for j in h})

def test(db,reasons,bound,occ,cnt,idxs,buckets,span,extra=None):
    tot=0;mx=0;free=0;errors=0;cost=0
    for t in idxs:
        i=t+bound
        prior=(1<<i)-1
        if buckets:
            mask=flags(reasons[t],buckets,span)
            allow=fullmask(mask,buckets,span,len(db))&prior
            if extra:
                k,z=extra
                allow&=fullmask(flags(reasons[t],k,z),k,z,len(db))
            assert all((allow>>j)&1 for j in reasons[t])
        else:allow=prior
        free+=allow.bit_count()/i
        v=recover(i,db,occ,cnt,allow)
        if v is None:errors+=1;continue
        tot+=v;mx=max(mx,v)
    return {'buckets':buckets,'span':span,'extra':extra,'n':len(idxs),'hints':tot,'max':mx,'errors':errors,'allowed_fraction':round(free/len(idxs),4)}

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--every',type=int,default=41)
    a.add_argument('--only',nargs=2,type=int)
    args=a.parse_args()
    vs,db,why,bd=read_proof(CNF,PROOF)
    occ,cnt=matrix(vs,db)
    idx=list(range(0,len(why),args.every))
    ns=[tuple(args.only)] if args.only else [(0,0)]+[(k,span) for k in (16,32,48,64,96) for span in (1,8,32,(len(db)+k-1)//k)]
    print(json.dumps({'db':len(db),'geometric':bd,'learned':len(why),'hints':sum(map(len,why)),'sample':len(idx)}),flush=True)
    for k,s in ns:
        print(json.dumps(test(db,why,bd,occ,cnt,idx,k,s)),flush=True)
