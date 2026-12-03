"""Enumerate exact inverse digit clusters for prescribed fourth-order candidate endpoints."""
from collections import defaultdict
from math import prod
import json
from pathlib import Path
from multiscale_exact import local_q,qi


def inverse_cluster(r,q):
    digits=[int(x) for x in str(q)]
    values=set()
    for background in ([0,9] if r==0 else [r]):
        states=[(background,background)]
        for delta in digits[:-1]:
            states=[(y,10*word+y) for x,word in states
                    for y in set((x+delta,x-delta)) if 0<=y<=9]
        for x,word in states:
            for t in {x+digits[-1],x-digits[-1]}:
                if not 0<=t<=9:continue
                mod=10**len(digits)
                J=word-(mod if r==0 and background==9 else r*(mod-1)//9)
                values.add(9*J+t-r)
    return {c for c in values if any(local_q(r,c,s)==q for s in (-1,0,1))}


def self_test():
    for r in range(9):
        for c in range(-120,121):
            for s in (-1,0,1):
                assert c in inverse_cluster(r,local_q(r,c,s))


def quintic(a,b,c,d,e):
    return [e*(e+3)//2,d*(2*e+3)//2,c*(2*e+3)//2+d*d//2,
            b*(2*e+3)//2+c*d,b*d+c*c//2,a*(2*e+3)//2+b*c,
            a*d+b*b//2,a*c,a*b,0,a*a//2]


def attempt(row, vary_b):
    a,e=row['a'],row['e']
    orig=row['ten_D_by_power']
    y=row['y']
    y4,y3,y1abs,y0abs=y[3],y[2],abs(y[1]),abs(y[0])
    bs={row['b']}
    if vary_b:
        # All b for the same a and the same highest nonzero cluster, including
        # both directions of approach to a zero fractional tail.
        bs={x//a for x in inverse_cluster((a*a//2)%9,orig[6]) if x%a==0 and x and (x//a)%2==0}
    offsets=set()
    c0=e*(e+3)//2
    for r in range(9):
        for x in inverse_cluster(r,orig[1]):
            if (2*x)%(2*e+3):continue
            d=2*x//(2*e+3)
            if (-c0-x)%9==r and d%2==0:offsets.add(d)
    trials=[]
    for b in sorted(bs):
        r7=(a*a//2+a*b)%9
        cs={x//a for x in inverse_cluster(r7,orig[5]) if x%a==0 and x//a%2==0}
        for c in sorted(cs):
            for d in sorted(offsets):
                if (a+b+c+d+e)%3:continue
                C=quintic(a,b,c,d,e)
                q=[orig[0]]+[qi(C,i) for i in range(1,9)]
                if [q[8],q[7],q[1]]!=[orig[6],orig[5],orig[1]]:continue
                trial=dict(b=b,c=c,d=d,q=q)
                rhs=4*q[6]-5*y3*y3
                if rhs%(10*y4):
                    trial['first_failed']='nonintegral quartic middle coefficient'
                else:
                    y2=rhs//(10*y4)
                    trial['y2']=y2
                    signs=[]
                    for s in (1,-1):
                        yy=[s*y0abs,s*y1abs,y2,y3,y4]
                        residuals=[4*q[i]+(5 if i==0 else 0)-5*sum(yy[j]*yy[i-j] for j in range(5) if 0<=i-j<=4)
                                   for i in range(9)]
                        signs.append({'y':yy,'residuals':residuals})
                    trial['possibilities']=signs
                    trial['first_failed']='none' if any(not any(x['residuals']) for x in signs) else 'square coefficient check'
                trials.append(trial)
    return dict(source={key:row[key] for key in ('a','b','d','e')},vary_b=vary_b,
                inverse_b=sorted(bs),inverse_d=sorted(offsets),trials=trials)


if __name__=='__main__':
    p=Path(__file__).parent
    self_test()
    rows=json.loads((p/'shifted-near-matches.json').read_text())
    data=[attempt(r,True) for r in rows]
    (p/'quintic-lift-results.json').write_text(json.dumps(data,indent=2)+'\n')
    for x in data:
        ts=x['trials']
        print(x['source'],len(x['inverse_b']),len(x['inverse_d']),len(ts),
              sum('y2' in t for t in ts),sum(t['first_failed']=='none' for t in ts))
