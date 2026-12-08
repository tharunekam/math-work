"""Independently check each subgroup witness and every final coset survivor."""
import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from itertools import combinations
import json
import subprocess
from math import isqrt
from pathlib import Path

from extra_generators import root


def add(left, right, gap, third, p=None):
    if left is None: return right
    if right is None: return left
    x,y = left
    t,v = right
    norm = (lambda a: a%p) if p else (lambda a: a)
    if x == t and norm(y+v) == 0:
        return None
    if x == t:
        numerator, denominator = 3*x*x+2*(gap+third)*x+gap*third, 2*y
    else:
        numerator, denominator = v-y,t-x
    slope = numerator*pow(denominator,-1,p) if p else numerator/denominator
    z = norm(slope*slope-gap-third-x-t)
    return z, norm(slope*(x-z)-y)


def residue(a,p):
    return a.numerator*pow(a.denominator,-1,p)%p


def reduction(pt,p):
    x,y=pt
    if x.denominator%p==0:
        assert y.denominator%p==0
        return None
    return residue(x,p),residue(y,p)


def group(pts,g,h,p):
    queue=deque([None])
    visited={None}
    while queue:
        pt=queue.popleft()
        for step in pts:
            new=add(pt,step,g,h,p)
            if new not in visited:
                visited.add(new)
                queue.append(new)
    return visited


def scale(pt,e,g,h):
    if e<0: return scale((pt[0],-pt[1]),-e,g,h)
    total=None
    while e:
        if e%2: total=add(total,pt,g,h)
        pt=add(pt,pt,g,h)
        e//=2
    return total


def parse_charts(filename):
    lines=iter(filename.open())
    for line in lines:
        chart,g,h,left,right,count=line.split()
        yield int(chart),list(map(F,(g,h,left,right))),[tuple(map(F,next(lines).split())) for _ in range(int(count))]


def read_witnesses(work):
    proofs=defaultdict(dict)
    for line in (work/"outside.log").open():
        kind,*values=line.split()
        if kind=="outside":
            chart,i,p,size,x,y=map(int,values)
            assert i not in proofs[chart]
            proofs[chart][i]=p,size,(x,y)
        else:
            chart,n,good,count=map(int,values)
            assert count==len(proofs[chart]) and count<=n and 0<=good<=64
    return proofs


def parse_run(path, proofs, bound, inner):
    totals=Counter()
    survivors=defaultdict(list)
    examined=set()
    for line in path.open():
        kind,*values=line.split()
        if kind=="candidate":
            chart,i,code=map(int,values)
            assert i in proofs[chart]
            if (i,code) in survivors[chart]: raise ValueError("duplicate candidate")
            survivors[chart].append((i,code))
            continue
        chart,n,vectors,*history=map(int,values)
        assert n==len(proofs[chart]) and chart not in examined
        assert vectors==n*((2*bound+1)**4-(0 if inner<0 else (2*inner+1)**4))
        assert len(history)%2==0 and 1<=len(history)//2<=24
        primes,counts=history[::2],history[1::2]
        assert primes==sorted(set(primes)) and vectors>=counts[0]
        assert counts==sorted(counts,reverse=True) and counts[-1]==len(survivors[chart])
        assert len(primes)==24 or counts[-1]==0
        examined.add(chart)
        totals.update(vectors=vectors,first_prime_survivors=counts[0],final_survivors=counts[-1])
    assert examined=={chart for chart,v in proofs.items() if v}
    return totals,survivors


def positive_control(work,proofs):
    for chart,(g,h,_,_),pts in parse_charts(work/"all-generators.in"):
        if not proofs[chart]: continue
        i=next(iter(proofs[chart]))
        chosen=pts[:4]+[pts[i]]
        # Repeated target labels make all finite abscissas into five square entries.
        fixture=" ".join(map(str,(chart,g,h,0,g,5)))+"\n"+"".join(f"{x} {y}\n" for x,y in chosen)
        one=work/"coset-control-witness.log"
        one.write_text(f"outside {chart} 4\n")
        out=subprocess.run([str((work/"certified_cosets").resolve()),str(one),"1"],
            input=fixture,text=True,capture_output=True,check=True).stdout
        codes=set()
        for line in out.splitlines():
            if line.startswith("candidate "):
                _,j,k,code=line.split()
                assert int(j)==chart and int(k)==4
                codes.add(int(code))
        assert codes==set(range(81))
        for code in range(81):
            digits=[]
            for _ in range(4):
                code,v=divmod(code,3)
                digits.insert(0,v-1)
            t=reduce(lambda a,b:add(a,b,g,h),[scale(t,e,g,h) for t,e in zip(pts,digits)],chosen[-1])
            assert t is not None
            assert all(root(t[0]+shift) is not None for shift in (0,g,h,0,g))
        return dict(type="repeated last two labels; exercises positive modular exits and rational group law",chart=chart,index=i,
            bound=1,returned_codes=len(codes),independently_checked_rational_points=81,stdout_sha256=sha256(out.encode()).hexdigest())
    raise ValueError("No outside point available for the control")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds",type=Path)
    parser.add_argument("work",type=Path)
    args=parser.parse_args()
    work=args.work
    seeds=json.loads(args.seeds.read_bytes())
    triples=list(combinations(range(5),3))
    proofs=read_witnesses(work)
    runs={}
    for bound,inner in ((8,-1),(15,8)):
        runs[bound]=parse_run(work/f"cosets-{bound}.log",proofs,bound,inner)
    audit=Counter()
    examples=[]
    full=[]
    for chart,(g,h,l,r),pts in parse_charts(work/"all-generators.in"):
        assert len(pts)==len(set(pts))
        for x,y in pts: assert y*y==x*(x+g)*(x+h)
        audit["curve_charts"]+=1
        audit["extra_points"]+=len(pts)-4
        if not proofs[chart]: continue
        audit["charts_with_certificate"]+=1
        byprime=defaultdict(list)
        for i,(p,size,coord) in proofs[chart].items():
            assert 4<=i<len(pts)
            byprime[p].append((i,size,coord))
        for p,certs in byprime.items():
            assert p>=3 and all(p%j for j in range(2,isqrt(p)+1))
            d,z=residue(g,p),residue(h,p)
            assert d*z*(d-z)%p
            known=group([reduction(t,p) for t in pts[:4]],d,z,p)
            audit["distinct_checked_subgroups"]+=1
            for i,size,coord in certs:
                actual=reduction(pts[i],p)
                assert coord==((-1,-1) if actual is None else actual)
                assert len(known)==size and actual not in known
                audit["certified_points"]+=1
                if len(examples)<5:
                    examples.append(dict(chart=chart,index=i,x=str(pts[i][0]),y=str(pts[i][1]),prime=p,
                        subgroup_size=size,reduction=coord))
        for bound,(_,candidates) in runs.items():
            for i,code in candidates[chart]:
                digits=[]
                for _ in range(4):
                    code,v=divmod(code,2*bound+1)
                    digits.insert(0,v-bound)
                assert code==0 and (bound==8 or max(map(abs,digits))>8)
                point=reduce(lambda a,b:add(a,b,g,h),[scale(t,e,g,h) for t,e in zip(pts,digits)],pts[i])
                assert point is not None and point not in pts[:4]
                x,y=point
                assert y*y==x*(x+g)*(x+h)
                if all(root(x+s) is not None for s in (0,g,h,l,r)):
                    seed,idx=divmod(chart,10)
                    labels=sorted(map(F,seeds[seed][2]["original_five_labels"]))
                    offset=x-labels[triples[idx][0]]
                    assert all(root(offset+c) is not None for c in labels)
                    full.append(dict(seed=seed,chart=chart,index=i,coefficients=digits,offset=str(offset)))
    audit["seed_shapes_with_certificate"]=len({chart//10 for chart,v in proofs.items() if v})
    hashes={f:sha256((work/f).read_bytes()).hexdigest() for f in
            ("all-generators.in","outside.log","cosets-8.log","cosets-15.log")}
    report=dict(seed_source_sha256=sha256(args.seeds.read_bytes()).hexdigest(),audit=audit,
        coset_runs={b:dict(stats) for b,(stats,_) in runs.items()},full_matches=full,examples=examples,
        sha256=hashes,positive_control=positive_control(work,proofs))
    (work/"coset-receipt.json").write_text(json.dumps(report,indent=2)+"\n")
    print(audit,report["coset_runs"],len(full))


if __name__=="__main__":
    main()
