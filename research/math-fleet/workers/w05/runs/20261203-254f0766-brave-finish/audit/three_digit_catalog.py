"""Enumerate exact one-step contradiction witnesses for ordinary first gaps."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys
here=Path(__file__).resolve().parent
base=here.parent/'resume-basis'
if not base.is_dir():
    base=here.parent/'coin/resume-basis'
# Bounds independently checked using integer finite search through dimension 16,
# two local duals, three existing duals, and the polynomial tail from 22.
rows=json.loads((base/'height3_search_rows.json').read_bytes())
mid=json.loads((here/'span-seventeen-eighteen-duals.json').read_bytes())
duals=json.loads((base/'height3_dual_rows.json').read_bytes())
charges={s:Fraction(w+2,1<<s) for s,w,*_ in rows if 7<=s<=16}
charges.update({s:Fraction(w+2,1<<s) for s,w,*_ in mid+duals[:3]})
def poly(s):
    m=2+s+1+comb(s+1,2)
    return 76+2*m*m
@lru_cache(None)
def allowance(s):
    assert s>=7
    st=max(22,s)
    ls=[poly(st+i) for i in range(5)]
    t=0
    while ls:
        t+=ls[0]
        ls=[y-x for x,y in zip(ls,ls[1:])]
    return Fraction(2*t,1<<st)+sum((q for i,q in charges.items() if i>=s),Fraction())
def run(s,keep=False):
    B=1<<s
    masks=[v for k in range(4) for v in combinations([1<<i for i in range(s)],k)]
    values=[(sum(v),len(v),v[0] if v else 0) for v in masks]
    def fits(n,q,lim):
        ss=s-(q.bit_length()-1)
        if ss<7:return False
        c=allowance(ss)
        return (lim-n)*c.denominator>B*c.numerator
    def route(n,k,low,lim):
        if k<=2:return True
        return bool(low and fits(n,low,lim))
    def one(u):
        A=B+u; lim=2*A
        if u.bit_count()<=3:
            if route(A,u.bit_count(),1,lim):return ('forward',A)
        p=1<<u.bit_length()
        if (p-u).bit_count()<=3:
            if route(B+p,(p-u).bit_count(),1,lim):return ('complement',B+p)
        def branch(z):
            # z None is case independent. In z=False the optimal multiset for
            # 2B is exactly {B,B}. In z=True the denomination 2B is available.
            centers=[(B,'B'),(A,'A')]
            if z==True:centers.append((2*B,'Z'))
            for C,name in centers:
                for m,k,low in values:
                    n=C+m
                    if n>=lim:continue
                    cand=k+1
                    if name=='B':
                        if n<A:continue
                        v=n-A
                        alt=1+v//B+(v%B).bit_count()
                    elif name=='A':
                        alt=n//B+(n%B).bit_count()
                        if z==True and n>=2*B:alt=min(alt,1+((n-2*B)%B).bit_count())
                    else:
                        v=n-A
                        alt=1+v//B+(v%B).bit_count()
                    if alt<=cand and route(n,k,low,lim):return (name,m,n)
            if z==False:
                for m,k,low in values:
                    if k>2 or m+2*B>=lim:continue
                    if k==2 and (m-low)*4>B:continue
                    if k==1 and low*4>B:continue
                    n=2*B+m; v=n-A
                    alt=1+v//B+(v%B).bit_count()
                    if alt>2+k:continue
                    # A distinct competing multiset invalidates {B,B}+mask.
                    # For one bit, append to rank-two 2B and use no-order-two.
                    # For two bits the other one is protected by the same step.
                    if k<2 or fits(n,low,lim):return ('B+B',m,n)
            return None
        ans=branch(None)
        if ans:return ('unconditional',ans)
        p=branch(True)
        if not p:return None
        n=branch(False)
        return ('split2B',p,n) if n else None
    witnesses={u:one(u) for u in range(1,B,2)}
    unknown=[u for u,v in witnesses.items() if v is None]
    return dict(s=s,tested=len(witnesses),excluded=len(witnesses)-len(unknown),survivors=unknown,**({'witnesses':{u:v for u,v in witnesses.items() if v}} if keep else {}))
if __name__=='__main__':
    ss=list(map(int,sys.argv[1:])) or list(range(7,12))
    records=[]
    for s in ss:
        r=run(s);records.append(r)
        print(s,r['excluded'],len(r['survivors']),r['survivors'][:30],flush=True)
    (here/'three-digit-catalog.json').write_text(json.dumps(records,indent=2)+'\n')
