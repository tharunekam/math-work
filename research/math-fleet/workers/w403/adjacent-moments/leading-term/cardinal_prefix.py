"""Exhaust prescribed cardinalities over unbounded indices by exact valuation and leading bounds."""
from collections import Counter
from functools import lru_cache
from math import factorial
from fractions import Fraction as F
from pathlib import Path
import json,sys,time
root=Path(__file__).resolve().parent
@lru_cache(maxsize=3000)
def rising(d,n):
    v=[1]
    for i in range(n):v.append(v[-1]*(d+i))
    return tuple(v)
def insert(row,e):
    w=1<<e
    return (1,*(row[i]+w*row[i-1] for i in range(1,len(row))),w*row[-1])
def moment(d,row):return sum(z*c for z,c in zip(row,rising(d,len(row)-1)))
def interval(d,n,row,tail):
    size=len(row)-1
    base=d+n-size
    lo_num=moment(base,row);lo_den=rising(base,size)[-1]*row[-1]
    # The ascending integers tail+1,... give the largest possible reciprocal factors.
    for e in range(tail+1,tail+1+n-size):row=insert(row,e)
    return lo_num,lo_den,moment(d,row),rising(d,n)[-1]*row[-1]
def run(s,t,M,dif):
    assert 0<M and M.bit_count()==1
    lo=M.bit_length()-1;c=F(2)**dif*F(factorial(s)*2,factorial(t+2))
    counts=Counter();open_prefix=[];hits=[];maxindex=lo
    def dec(fixed,d,row,exps,limit,last):
        y=moment(d,row)
        while y<fixed and len(exps)<limit:
            v=fixed-y;e=(v&-v).bit_length()-1
            if e<=last:return None
            row=insert(row,e);y=moment(d,row);exps=(*exps,e);last=e
        return exps if y==fixed and len(exps)==limit else None
    def visit(S,T,rs,rt,j):
        nonlocal maxindex
        counts['nodes']+=1;maxindex=max(maxindex,j);x=moment(1,rs);y=moment(3,rt)
        if len(S)==s or len(T)==t:
            if len(S)==s:
                extend=dec(x,3,rt,T,t,j)
                if extend and sum(S)-sum(extend)==dif:hits.append((S,extend))
            else:
                extend=dec(y,1,rs,S,s,j)
                if extend and sum(extend)-sum(T)==dif:hits.append((extend,T))
            counts['completed_one_side']+=1;return
        # Positive reciprocal monomials allow a coarse enclosure before filling
        # all remaining places. For any chosen subset of assigned positions the
        # rest has length n-r, first reciprocal at most 1/2^(j+1), and first
        # normalized coefficient at most 2/(d+n-r-1); successive terms decrease.
        A0=moment(1+s-len(S),rs);A1=rising(1+s-len(S),len(S))[-1]*rs[-1]
        B0=moment(3+t-len(T),rt);B1=rising(3+t-len(T),len(T))[-1]*rt[-1]
        ds=(s-len(S))*((2<<j)-1);dt=(t-len(T)+2)*((2<<j)-1)
        left=c.numerator*A0*B1;right=c.denominator*B0*A1
        if left*(ds+2)<right*ds or left*dt>right*(dt+2):
            counts['magnitude']+=1;return
        a,b,A,B=interval(1,s,rs,j);f,g,F1,G=interval(3,t,rt,j)
        if c.numerator*A*g<c.denominator*f*B or c.numerator*a*G>c.denominator*F1*b:
            counts['magnitude']+=1;return
        if x==y:
            open_prefix.append((S,T));return
        e=(abs(x-y)&-abs(x-y)).bit_length()-1
        if e<=j:counts['inconsistent']+=1;return
        for i in range(j+1,e):
            visit((*S,i),(*T,i),insert(rs,i),insert(rt,i),i)
        visit((*S,e),T,insert(rs,e),rt,e)
        visit(S,(*T,e),rs,insert(rt,e),e)
    visit((lo,),(lo,),(1,M),(1,M),lo)
    return dict(s=s,t=t,M=M,dif=dif,counts=counts,maxindex=maxindex,open_prefix=open_prefix,hits=hits)
def census(nmax):
    src=json.loads((root/f'leading-pairs-{nmax}.json').read_bytes());f=root/f'cardinal-prefix-{nmax}.jsonl'
    seen={} if not f.exists() else {(r['s'],r['t'],r['M'],r['dif']):r for r in map(json.loads,f.read_text().splitlines())}
    for s,t,tests in src['surviving']:
        for M,d in tests:
            key=(s,t,M,d)
            if key in seen:continue
            z=run(s,t,M,d);print(s,t,M,d,z['counts']['nodes'],len(z['open_prefix']),len(z['hits']),flush=True)
            with f.open('a') as out:out.write(json.dumps(z,separators=(',',':'))+'\n')
if __name__=='__main__':census(int(sys.argv[1]))
