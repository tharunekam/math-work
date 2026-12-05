"""Test all rational origins/four poles retaining m of the marked abscissas."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json
import sys
sys.set_int_max_str_digits(0)
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'branch-origins'))
from replay_edges import candidates

def marked(t,s):
    assert s*s==33*t*t+46*t+17
    b=12*t+7;c=12*t*t+19*t+8;A=b*c
    roots=(-b,-c,-A)
    assert len(set(roots))==3
    values=(0,t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24))
    assert len(set(values))==6
    pool=set(map(Q,roots))
    for x in values:
        square=(1+x)*(1+b*x)*(1+c*x)
        assert square>=0 and isqrt(square)**2==square
        z=A*x
        pool.add(Q(z))
        for i,e in enumerate(roots):
            if z!=e:
                e1,e2=[r for j,r in enumerate(roots) if i!=j]
                pool.add(e+Q((e-e1)*(e-e2),z-e))
    return roots,pool

def check(t,s,m):
    roots,pool=marked(t,s)
    hits={};stats=Counter();stats['pool']=len(pool)
    for sign in (1,-1):
        E=sorted(sign*e for e in roots)
        V=[sign*z for z in pool if sign*z>E[-1]]
        data=[(z,z.denominator,[z.numerator-e*z.denominator for e in E]) for z in V]
        need=m
        for w in combinations(data,need):
            stats['sets']+=1
            L=lcm(*(z[1] for z in w))
            g=[gcd(*(z[2][i] for z in w)) for i in range(3)]
            top=[(g[i]-1)//(L*(E[-1]-E[i])) for i in range(2)]
            if min(top)<1:continue
            stats['gcd_survivors']+=1
            k,qs=candidates(g,L,E,top);stats['q_tests']+=len(qs)
            for q in qs:
                o=E[k]+Q(g[k],L*q)
                if o<=E[-1] or any(z[0]<=o for z in w):continue
                if any((Q(g[i],L)/(o-v)).denominator!=1 for i,v in enumerate(E)):continue
                dif=[o-v for v in E]
                h=Q(lcm(*(v.numerator for v in dif)),gcd(*(v.denominator for v in dif)))
                abc=tuple(sorted(int(h/j) for j in dif))
                assert gcd(*abc)==1
                xs=[int(x) for z in V if (x:=(z-o)/h)>0 and x.denominator==1]
                assert len(xs)>=need
                ys={x:isqrt(prod(1+a*x for a in abc)) for x in xs}
                if any(y*y!=prod(1+a*x for a in abc) for x,y in ys.items()):continue
                hits.setdefault(abc,{}).update(ys)
    return dict(stats=stats,models=[[a,sorted(xs.items())] for a,xs in hits.items()])

def run(depth,need):
    name=p/f'negative-origins-m{need}-depth{depth}.jsonl'
    total=Counter()
    with name.open('w',buffering=1) as out:
        for start,s0 in [(-1,2),(-4,19)]:
            B=-(33*start+23);s=s0
            for n in range(depth+1):
                t=(-B-23)//33
                assert B==-(33*t+23)
                if t!=-1:
                    res=check(t,s,need)
                    total.update(res['stats'])
                    # t can be recovered exactly by the recorded index recurrence.
                    row={'seed':start,'index':n,'t_digits':len(str(-t)),**res}
                    print(json.dumps(row,separators=(',',':')),file=out)
                    if res['models']:print(t, res['models'],flush=True)
                B,s=1057*B+6072*s,184*B+1057*s
    print(need,depth,total,flush=True)

if __name__=='__main__':run(*map(int,sys.argv[1:]))
