#!/usr/bin/env python3
"""Independent finite check: Python integers, SymPy factorint, exact isqrt and
binary cube root. Also brute-force the small atlas without packed buckets."""
import argparse, hashlib, itertools, json, math
from collections import defaultdict
from pathlib import Path
from sympy import factorint

MODS=(7,9,13,19,31,37,43,61,67,73,79,97)
RES={p:{x**3%p for x in range(p)} for p in MODS}
def icbrt(n):
    assert n>=0
    lo,hi=0,1<<((n.bit_length()+2)//3)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**3<=n: lo=m
        else: hi=m-1
    return lo

def readstrips(p):
    s=[tuple(map(int,x.split())) for x in p.read_text().splitlines()]
    assert s==sorted(set(s))
    for a,b,c,d,e,f in s:
        assert len({a,b,c,d,e,f})==6 and 0<a<c<e and a<b and c<d and e<f
        assert math.gcd(a,b,c,d,e,f)==1 and b**3-a**3==d**3-c**3==f**3-e**3
    return s

def small_atlas(n):
    d=defaultdict(list)
    for b in range(2,n+1):
        for a in range(1,b):
            gap=b**3-a**3
            if gap%9==0: d[gap].append((a,b))
    ans=set()
    for pairs in d.values():
        for t in itertools.combinations(sorted(pairs),3):
            roots=sum(t,())
            if len(set(roots))==6:
                g=math.gcd(*roots);ans.add(tuple(x//g for x in roots))
    return sorted(ans)

def bounded_divisors(f,lim):
    out=[1]
    for p,k in f.items():
        powers=[int(p)**i for i in range(1,int(k)+1)]
        out += [x*z for x in out for z in powers if x*z<=lim]
    return out

def check(s,qs):
    fields=('divisors','positive_pairs','old_columns','eight_distinct','residue_pass','reduced_cube_hits','distinct_hits')
    rows={q:dict.fromkeys(fields,0) for q in qs}
    qf={q:factorint(q) for q in qs}
    for a,b,c,d,e,f in s:
        D=c**3-a**3;E=e**3-a**3
        df=factorint(D)
        assert math.prod(int(p)**int(k) for p,k in df.items())==D
        for q in qs:
            t=rows[q];dd=D*q**3;ee=E*q**3
            fac=dict(df)
            for p,k in qf[q].items():fac[p]=fac.get(p,0)+3*k
            hs=bounded_divisors(fac,icbrt(dd-1));t['divisors']+=len(hs)
            assert len(hs)==len(set(hs))
            for h in hs:
                # Different formulation of the quadratic: a(a+h)=(dd/h-h^2)/3.
                u=dd//h-h*h
                if u%3:continue
                disc=h*h+4*(u//3);r=math.isqrt(disc)
                if r*r!=disc or r<=h or (r-h)%2:continue
                x=(r-h)//2;y=x+h
                assert y**3-x**3==dd
                t['positive_pairs']+=1
                if x in (q*a,q*b):t['old_columns']+=1;continue
                eight={q*a,q*b,q*c,q*d,q*e,q*f,x,y}
                t['eight_distinct']+=len(eight)==8
                z3=x**3+ee
                t['residue_pass']+=all(z3%p in RES[p] for p in MODS)
                z=icbrt(z3)
                if z**3!=z3 or math.gcd(q,x,y,z)!=1:continue
                t['reduced_cube_hits']+=1;t['distinct_hits']+=len(eight|{z})==9
    return [{'q':q,**rows[q]} for q in qs]

def main():
    p=argparse.ArgumentParser();p.add_argument('atlas',type=Path);p.add_argument('small',type=Path);p.add_argument('small_result',type=Path);p.add_argument('primary',type=Path);p.add_argument('qs',nargs='+',type=int);a=p.parse_args()
    s=readstrips(a.atlas);sm=readstrips(a.small);assert small_atlas(1000)==sm
    # Audit finite local premise independently, not as a new Lean claim.
    c={x**3%9 for x in range(9)};overlap=[len(c&{(x+j)%9 for x in c}) for j in range(1,9)];assert max(overlap)<=2
    small=check(sm,list(range(1,11)));assert small==json.loads(a.small_result.read_text())['per_denominator']
    full=check(s,a.qs)
    r=json.loads(a.primary.read_text());byq={x['q']:x for x in r['per_denominator']}
    assert all(t==byq[t['q']] for t in full)
    print(json.dumps({'complete':True,'small_atlas_n':1000,'small_atlas_size':len(sm),'small_all_q_match':10,'atlas_sha256':hashlib.sha256(a.atlas.read_bytes()).hexdigest(),'atlas_size':len(s),'minimum_max_root':min(map(max,s)),'maximum_max_root':max(map(max,s)),'primitive_gap_multiple9':sum((x[1]**3-x[0]**3)%9==0 for x in s),'overlap_mod9':overlap,'sampled_all_strips':full},indent=2))
if __name__=='__main__':main()
