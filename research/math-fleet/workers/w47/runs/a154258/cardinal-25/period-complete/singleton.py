"""Exclude a full period-prime pool using gcd tests and free singleton slots."""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd, isqrt, prod
from pathlib import Path
import json
import subprocess


def fibonacci_pair(n):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)
        d=a*a+b*b
        a,b=(c,d) if bit=="0" else (d,c+d)
    return a,b


def primes_upto(n):
    flags=bytearray(b"\x01")*(n+1)
    flags[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i in range(2,n+1) if flags[i]]


def divide_out(x,p):
    while x%p==0:
        x//=p
    return x


def singleton_bound(R,D,limit):
    # Any exact multiplicative decomposition of R gives an upper bound
    # on the number of its distinct prime divisors, even if two components
    # share some primes. Fibonacci divisors often provide useful splits.
    remaining=R
    pieces=[]
    for d in sorted({x for i in range(1,isqrt(D)+1) if D%i==0 for x in [i,D//i]}):
        f,_=fibonacci_pair(d)
        c=gcd(remaining,f)
        if c>1:
            pieces.append(c)
            remaining//=c
    if remaining>1:pieces.append(remaining)
    assert prod(pieces)==R
    lower=limit+1
    counts=[]
    for c in pieces:
        power=1
        h=0
        while power*lower<=c:
            power*=lower;h+=1
        assert power<=c<power*lower
        counts.append(h)
    return sum(counts),[[str(c),h] for c,h in zip(pieces,counts)]


def witnesses(primes,prior):
    from sympy import factorint
    proof={}
    def add(p):
        if p<=200000 or str(p) in proof:return
        if str(p) in prior:
            rows=[[row["prime"],row["exponent"],row["base"]] for row in prior[str(p)]]
            for q,_,_ in rows:add(q)
            proof[str(p)]=rows
            return
        factors=factorint(p-1)
        rows=[]
        for q,e in factors.items():
            q,e=int(q),int(e)
            add(q)
            a=2
            while pow(a,p-1,p)!=1 or gcd(pow(a,(p-1)//q,p)-1,p)!=1:
                a+=1
            rows.append([q,e,a])
        proof[str(p)]=rows
    for p in primes:add(p)
    return proof


def verify(primes,proof):
    checked=set()
    def visit(p):
        if p in checked:return
        if p<=200000:
            assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        else:
            rows=proof[str(p)]
            assert len(set(q for q,_,_ in rows))==len(rows)
            assert all(2<=q<p and e>=1 for q,e,_ in rows)
            assert prod(q**e for q,e,_ in rows)==p-1
            for q,e,a in rows:
                visit(q)
                assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
        checked.add(p)
    for p in primes:visit(p)


def matrices(shifts,primes):
    rows=[]
    for p in sorted(primes):
        mask=defaultdict(int)
        for i,s in enumerate(shifts):
            mask[s%p] |= 1<<i
        rows.append(tuple(mask.values()))
    return rows


def exact_search(shifts,rows,free,max_nodes):
    nodes=0
    def visit(live,unassigned,singletons):
        nonlocal nodes
        nodes+=1
        if nodes>max_nodes:
            raise OverflowError
        k=live.bit_count()
        if k<=singletons:
            return True
        gains=[]
        for row in unassigned:
            peak=max((m&live).bit_count() for m in row)
            if peak<=1:
                singletons+=peak
            else:
                gains.append((peak,row))
        if k<=singletons:
            return True
        total=sum(peak for peak,_ in gains)+singletons
        if total<k:
            return False
        i=max(range(len(gains)),key=lambda j:gains[j][0])
        best,pivot=gains.pop(i)
        need=max(1,k-(total-best))
        remaining=[row for _,row in gains]
        options=sorted(((x.bit_count(),x) for mask in pivot if (x:=mask&live).bit_count()>=need),reverse=True)
        return any(visit(live ^ covered,remaining,singletons) for _,covered in options)
    try:
        feasible=visit((1<<len(shifts))-1,rows,free)
    except OverflowError:
        feasible=None
    return feasible,nodes


def native_search(X,rows,h,max_nodes,binary):
    lines=[f"{len(X)} {len(rows)} {h}"]
    for p in rows:
        labels={}
        col=[labels.setdefault(x%p,len(labels)) for x in X]
        lines.append(str(len(labels))+" "+" ".join(map(str,col)))
    raw=subprocess.check_output([binary,str(max_nodes)],text=True,input="\n".join(lines)+"\n")
    ok,nodes,cuts=map(int,raw.split())
    return (None if ok<0 else bool(ok)),nodes,cuts


def audit(D,parity,upper,limit,max_nodes,guess=None,known=(),binary=None):
    fib=[0,1]
    while len(fib)<=upper:
        fib.append(fib[-2]+fib[-1])
    X=sorted({a+b*b for a in fib[2:] for b in fib[2:] if (a%2 or b%2) and (a+b*b)%2!=parity})
    a,b=fibonacci_pair(D)
    G=gcd(a,b-1)
    R=G
    rows=[]
    for p in primes_upto(limit):
        if R%p==0:
            R=divide_out(R,p)
            if p!=2:rows.append(p)
    if guess is None:
        from sympy import factorint
        found=set()
        prior={}
        for path in known:
            prior.update(json.loads(Path(path).read_text()))
        for p in sorted(map(int,prior)):
            if p>limit and R%p==0:
                R=divide_out(R,p)
                found.add(p)
        for i,x in enumerate(X):
            for j in range(i):
                d=gcd(R,x-X[j])
                if d==1:continue
                # Only a discovery hint. The replay checks the prime
                # certificates, and repeats all gcds on the final cofactor.
                for p in factorint(d):
                    R=divide_out(R,int(p));found.add(int(p))
        extra=sorted(found)
        certificates=witnesses(extra,prior)
    else:
        extra=sorted(guess["extra"])
        certificates=guess["certificates"]
        for p in extra:
            assert R%p==0 and p>limit
            R=divide_out(R,p)
        for i,x in enumerate(X):
            assert all(gcd(R,x-X[j])==1 for j in range(i))
    verify(extra,certificates)
    rows+=extra
    # Each remaining distinct prime exceeds limit and can cover one sampled
    # shift. Use integer inequalities throughout, including the R=1 case.
    h,components=singleton_bound(R,D,limit)
    if binary:
        ok,nodes,cuts=native_search(X,rows,h,max_nodes,binary)
    else:
        ok,nodes=exact_search(X,matrices(X,rows),h,max_nodes)
    result=dict(period=D,parity=parity,index_max=upper,shifts=len(X),largest_shift=X[-1],
                trial_limit=limit,explicit_primes=len(rows),extra=extra,cofactor=str(R),
                singleton_allowance=h,components=components,
                relaxed_cover=ok,nodes=nodes,node_limit=max_nodes,
                certificates=certificates)
    if binary:result.update(method="native-weighted",capacity_cuts=cuts)
    return result


if __name__=="__main__":
    parser=ArgumentParser()
    for name in ["period","parity","upper","trial_limit","max_nodes"]:
        parser.add_argument(name,type=int)
    parser.add_argument("--replay")
    parser.add_argument("--known",nargs="*",default=())
    parser.add_argument("--binary")
    args=parser.parse_args()
    extra=None if not args.replay else json.loads(Path(args.replay).read_text())
    print(json.dumps(audit(args.period,args.parity,args.upper,args.trial_limit,args.max_nodes,extra,args.known,args.binary),indent=2))
