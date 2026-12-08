"""Independently count the prescribed squarefree denominators and check all exact five-label hits."""
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from asymmetric_report import certificate
from transpose_search import rational_square


def ndiv(n):
    out=1
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            n//=p;e+=1
        out*=e+1;p=3 if p==2 else p+2
    return out*(2 if n>1 else 1)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for x in ['raw','charts','receipt','time']:cli.add_argument('--'+x,type=Path,required=True)
    cli.add_argument('--primes',type=int,nargs='+',required=True)
    cli.add_argument('--support',type=int,nargs=2,required=True)
    cli.add_argument('--required-any',type=int,nargs='*',default=[])
    o=cli.parse_args();p=o.primes;lo,hi=o.support
    assert len(set(p))==len(p) and all(v>2 and ndiv(v)==2 for v in p)
    qlist=[(math.prod(ss),len(ss)) for k in range(lo,hi+1) for ss in combinations(p,k) if not o.required_any or set(ss)&set(o.required_any)]
    qs={q for q,_ in qlist}
    data=json.loads(o.charts.read_text())
    done=set();found={};candidates=survivors=groups=ch_candidates=0;witnesses=[]
    for line in o.raw.read_text().splitlines():
        kind,*args=line.split();fields=list(map(int,args))
        if kind=='hit':
            i,n,q=fields;D,ss,zz=data[i];known=set(map(F,zz));z=F(n,q)**2
            assert q in qs and math.gcd(n,q)==1 and n>=0
            rr=[F(0),F(D),*map(F,ss)]
            assert all(rational_square(r+z) for r in rr)
            assert z not in found.setdefault(i,set());found[i].add(z)
            if z not in known:
                proof=certificate(rr,sorted(known|{z}));witnesses.append(proof);print('FIVE',proof,flush=True)
            continue
        assert kind=='group'
        D,first,N,c,s,h,overlap=fields
        ordered=[j for j,rec in enumerate(data) if rec[0]==D]
        place=ordered.index(first);ids=set(ordered[place:place+N]);assert len(ids)==N
        assert ids.isdisjoint(done) and all(data[i][0]==D for i in ids)
        assert sum(len(found.get(i,set())) for i in ids)==h
        done|=ids
        D0=D//4 if D%4==0 else D
        scale=ndiv(D0);weights={}
        for pr in p:
            d=D0;e=0
            while d%pr==0:d//=pr;e+=1
            if e:weights[pr]=e+1
        expected=sum((1<<(k-1))*scale//math.prod(v for pr,v in weights.items() if q%pr==0) for q,k in qlist)
        assert c==(expected if D%4!=2 else 0)
        assert c+overlap==(sum(1<<(k-1) for _,k in qlist)*scale if D%4!=2 else 0)
        groups+=1;candidates+=c;ch_candidates+=N*c;survivors+=s
    assert done==set(range(len(data)))
    for i,(_,_,zs) in enumerate(data):
        required={F(z) for z in zs if math.isqrt(F(z).denominator) in qs}
        assert found.get(i,set())&set(map(F,zs))==required
    out=dict(support=sorted(set(k for _,k in qlist)),prime_pool=p,required_any=o.required_any,denominators=len(qs),
             least_denominator=min(qs),greatest_denominator=max(qs),charts=len(data),groups=groups,
             distinct_factor_pairs_per_group=candidates,chart_candidate_pairs=ch_candidates,
             exact_square_survivors_tested=survivors,full_five_hits=sum(map(len,found.values())),
             witnesses=witnesses,elapsed_seconds=float(o.time.read_text()),
             raw_sha256=hashlib.sha256(o.raw.read_bytes()).hexdigest(),
             chart_sha256=hashlib.sha256(o.charts.read_bytes()).hexdigest())
    o.receipt.write_text(json.dumps(out,indent=2)+'\n');print(out)


if __name__=='__main__':main()
