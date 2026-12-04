"""All integer complement pairs for a fixed elliptic chord, with a proven finite bound.

Input coordinates x on y^2=1+A x+B x^2+C x^3; signs of ordinates free.
This does not test all points on the curve: the chord must pass through R.
Only the nine empirically observed four-input quadratic fibers are used.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json

D=Path(__file__).resolve().parent


def search(abc,first,second,y1,y2,cap=20000):
    A=sum(abc);B=sum(a*b for a,b in combinations(abc,2));C=prod(abc)
    def f(t):return ((C*t+B)*t+A)*t+1
    assert f(first)==y1*y1 and f(second)==y2*y2
    slope=Q(y1-y2,first-second)
    h=(slope*slope-B)/C-first-second
    k=y1+slope*(h-first)
    assert f(h)==k*k
    fp=3*C*h*h+2*B*h+A
    def large(n):
        return (n>=2*abs(h)+2 and n*n*C>=8*abs(fp) and n*C>=B and n**3*C>1024*k*k)
    row={'fixed_marks':[first,second],'R':[str(h),str(k)],'cap_for_smaller_mark':cap}
    if not large(cap):return {**row,'complete':False,'reason':'proven smaller-mark bound exceeds selected enumeration budget'}
    lo=0;hi=cap
    while hi-lo>1:
        mid=(lo+hi)//2
        if large(mid):hi=mid
        else:lo=mid
    # For t<=u both positive and t>=hi, |C(t-h)(u-h)| >= C*t*u/4 >= 2|F'(h)|.
    # Squared together with the chord identity this would imply t^2*u<=1024*k^2/C.
    # The strict final inequality defining large(hi) contradicts that implication.
    pairs=set(); checked_small=[]
    for t in range(1,hi):
        v=f(t);Y=isqrt(v)
        if Y*Y!=v:continue
        checked_small.append(t)
        for y in [Y,-Y]:
            if t==h:
                if y!=k or k==0:continue
                m=fp/(2*k)
            else:m=(y-k)/(t-h)
            u=(m*m-B)/C-h-t
            if u.denominator!=1 or u<=t:continue
            u=int(u);w=k+m*(u-h)
            assert w*w==f(u) and w.denominator==1
            assert (fp-C*(t-h)*(u-h))**2==4*k*k*(C*(t+u+h)+B)
            pairs.add((t,u))
    return {**row,'complete':True,'exclusive_bound_for_smaller_mark':hi,'square_inputs_before_bound':checked_small,
            'all_distinct_positive_pairs':sorted(pairs),'pairs_disjoint_from_fixed':sorted(p for p in pairs if not set(p)&{first,second})}


def main():
    inp=json.loads((D/'free-intercept-fibers.json').read_text())['fibers'];out=[]
    for rr in inp:
        abc=rr['abc'];xs=rr['x'];ys={x:s*isqrt(prod(a*x+1 for a in abc)) for x,s in zip(xs,rr['signs'])}
        for a,b in combinations(xs,2):
            row=search(abc,a,b,ys[a],ys[b]);row['abc']=abc;row['fiber']=xs
            if row['complete']:
                expected=tuple(sorted(set(xs)-{a,b}));assert expected in row['pairs_disjoint_from_fixed']
            out.append(row)
    known={tuple(r['abc']):set(r['x']) for r in json.loads((D/'single-fiber-catalog.json').read_text())['models']}
    discoveries=[]
    for row in out:
        if row['complete']:
            fresh=sorted({x for p in row['all_distinct_positive_pairs'] for x in p}-known[tuple(row['abc'])]);
            if fresh:discoveries.append([row['abc'],row['fixed_marks'],fresh])
    result={'complete':sum(r['complete'] for r in out),'total':len(out),'discoveries':discoveries,'cases':out,
            'scope':'All distinct positive pairs on a chord through each completed fixed rational R; no bound on either mark in that conclusion. Other pairs and other curves remain possible.'}
    (D/'complement-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k!='cases'})


if __name__=='__main__':main()
