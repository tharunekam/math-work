"""Exact signed four-cycle test for rational square-additive rows."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,hashlib,json,subprocess,sys

def qroot(x):
    x=F(x)
    if x<0:return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    if a*a==x.numerator and b*b==x.denominator:return F(a,b)

def solve_square_parameter(a,b,c,d,T):
    """Recover offsets from T=(A+B)(C+D) for signed rational roots."""
    Z=T*T
    P,Q,R=Z-(c-d)**2,-2*(a+b-c-d)*Z,((a-b)**2-Z)*Z
    if P==0:
        if Q==0:
            assert R!=0
            return set()
        ys={-R/Q}
    else:
        disc=qroot(Q*Q-4*P*R)
        if disc is None:return set()
        ys={(-Q+disc)/(2*P),(-Q-disc)/(2*P)}
    ans=set()
    for y in ys:
        X=qroot(y)
        if X:
            A=(X+(a-b)/X)/2
            t=A*A-a
            if all(qroot(t+i) is not None for i in (a,b,c,d)):ans.add(t)
    return ans

def offsets(columns,m,n):
    a,b,c,d=columns
    if not m or not n or m==n:return set()
    L,H=(a-b)*(c-d),(a-c)*(d-b)
    assert L%m==H%n==0
    s=qroot(F(H//n+L//m,m-n))
    if not s:return set()
    # Simultaneously negating the signed product T can be accommodated by
    # negating C,D. The inverse depends only on T squared.
    return solve_square_parameter(a,b,c,d,m*s)

@cache
def factor(n):
    n=abs(n);p=2;f=Counter()
    if n==0:raise ValueError("columns must be distinct")
    while p*p<=n:
        while n%p==0:f[p]+=1;n//=p
        p=3 if p==2 else p+2
    if n>1:f[n]+=1
    return f

def orderings(n):
    for a,b,c,d in combinations(range(n),4):
        yield (a,b,c,d)
        yield (a,b,d,c)
        yield (a,c,d,b)

def plan(roots,I):
    i,j,k,l=I
    A,B,C,D=[roots[x]**2 for x in I]
    def gap(i,j):
        return factor(roots[i]-roots[j])+factor(roots[i]+roots[j])
    lf=gap(i,j)+gap(k,l);hf=gap(i,k)+gap(l,j)
    L,H=(A-B)*(C-D),(A-C)*(D-B)
    assert prod(p**e for p,e in lf.items())==abs(L)
    assert prod(p**e for p,e in hf.items())==abs(H)
    primes=sorted(lf.keys()|hf.keys())
    fs=[(p,lf[p],hf[p]) for p in primes]
    return L,H,fs,prod(1+a+b for _,a,b in fs)

def fixtures():
    # Direct rational tests of the offset inversion for all 16 signs.
    for row,roots in [(F(0),[1,2,3,4,6]),(F(-7),[0,1,4,6,8]),
                      (F(-1578151574,225450225),[F(u,15015) for u in
                        (225450226,649296649,832785526,918569926,1256651551)])]:
        cols=[F(x*x-row) for x in roots]
        assert all(x.denominator==1 for x in cols)
        cols=list(map(int,cols))
        hits=0
        for I in orderings(5):
            a,b,c,d=[cols[i] for i in I]
            L,H=(a-b)*(c-d),(a-c)*(d-b)
            for ss in product([-1,1],repeat=3):
                A,B,C,D=[F(s*roots[i]) for i,s in zip(I,(1,)+ss)]
                r=(A+B)*(C+D)/((A+C)*(B+D))
                if L%r.numerator==H%r.denominator==0:
                    assert row in offsets([a,b,c,d],r.numerator,r.denominator)
                    hits+=1
        assert hits>0

def run(seeds,number,engine,only,selected=None):
    known,roots,_=json.loads(seeds.read_bytes())[number-1]
    columns=[x*x for x in roots]
    configs=[]
    for index,I in enumerate(orderings(len(columns))):
        if selected is not None and index not in selected:continue
        L,H,fs,count=plan(roots,I)
        if only and tuple(I)!=only:continue
        configs.append((I,L,H,fs,count))
    assert configs
    data="".join(" ".join(map(str,[j,L,H,len(fs),*(v for block in fs for v in block)]))+"\n" for j,(I,L,H,fs,w) in enumerate(configs))
    command=[str(engine.resolve())] if engine.suffix!=".py" else [sys.executable,str(engine.resolve())]
    proc=subprocess.run(command,input=data,capture_output=True,text=True,check=True)
    receipts=[list(map(int,line.split())) for line in proc.stderr.splitlines()]
    assert [r[:2] for r in receipts]==[[j,p[-1]] for j,p in enumerate(configs)]
    found={}; seen=Counter()
    for line in proc.stdout.splitlines():
        j,m,n=map(int,line.split());seen[j]+=1
        assert gcd(m,n)==1
        I=configs[j][0]
        for t in offsets([columns[i] for i in I],m,n):
            hits=tuple(i for i,c in enumerate(columns) if qroot(t+c) is not None)
            assert set(I).issubset(hits)
            found[t]=hits
    assert all(seen[j]==surv for j,_,surv in receipts)
    old={F(x)**2-columns[0] for x in known}
    # Each known integral row has all four-cycle choices available.
    assert all(found.get(t)==tuple(range(len(columns))) for t in old)
    return {"table":number,"seeds_sha256":hashlib.sha256(seeds.read_bytes()).hexdigest(),
            "engine_output_sha256":hashlib.sha256(proc.stdout.encode()).hexdigest(),
            "plans":[{"order":I,"primitive_unsigned_ratios":cost,"signed_square_survivors":s} for (I,_,_,_,cost),(_,_,s) in zip(configs,receipts)],
            "total_primitive_unsigned_ratios":sum(x[1] for x in receipts),"total_signed_square_survivors":sum(seen.values()),
            "known_rows":len(old),"additional_rows":[[t.numerator,t.denominator,list(found[t])] for t in sorted(found.keys()-old)]}
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__); p.add_argument("--seeds",type=Path,required=True);p.add_argument("--table",type=int,required=True)
    p.add_argument("--engine",type=Path,required=True);p.add_argument("--output",type=Path,required=True);p.add_argument("--order",nargs=4,type=int)
    p.add_argument("--campaign",type=Path);p.add_argument("--level",type=int,choices=(5,6,7))
    a=p.parse_args();fixtures()
    if bool(a.campaign) != bool(a.level):p.error("--campaign and --level are used together")
    if a.campaign and a.order:p.error("--order and --campaign are alternative selectors")
    selected=None
    if a.campaign:
        c=json.loads(a.campaign.read_bytes())
        assert c["seeds_sha256"]==hashlib.sha256(a.seeds.read_bytes()).hexdigest()
        assert c["orderings"]==[list(order) for order in orderings(6)]
        t=next(t for t in c["tables"] if t["table"]==a.table)
        selected=set(t["plans"][str(a.level)]["indices"])
    v=run(a.seeds,a.table,a.engine,tuple(a.order or []),selected)
    if a.campaign:
        v["coverage_level"]=a.level;v["campaign_sha256"]=hashlib.sha256(a.campaign.read_bytes()).hexdigest()
    a.output.write_text(json.dumps(v,indent=2)+"\n")
    print(json.dumps({k:v[k] for k in ("table","total_primitive_unsigned_ratios","total_signed_square_survivors","known_rows","additional_rows")}))
