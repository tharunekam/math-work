"""Exact rational halving on three generator points and the two independent 2-torsion points."""
from pell_ec import *
import argparse,json

def rt(q):
    if q<0:return None
    n=isqrt(q.numerator);d=isqrt(q.denominator)
    return F(n,d) if n*n==q.numerator and d*d==q.denominator else None

def all_halves(P,e,C):
    if P is None:return []
    x,y=P
    roots=[rt(x-z) for z in e]
    if None in roots:return []
    out=set()
    for mask in range(8):
        a,b,c=[-r if ((mask>>i)&1) else r for i,r in enumerate(roots)]
        if a*b*c!=-y:continue
        w=a*b+a*c+b*c
        h=(x+w,-y-(a+b+c)*w)
        assert C.add(h,h)==P
        out.add(h)
    return sorted(out,key=lambda h:(h[0].denominator.bit_length()+abs(h[0].numerator).bit_length(),h[0],h[1]))

def scan(t,s):
    a,b,c=1,12*t+7,12*t*t+19*t+8;C=Curve(a,b,c)
    e=list(map(F,(-a*b,-a*c,-b*c)))
    xs=known(t,s)
    seeds=[point(xs[i],a,b,c) for i in (0,2,3)] + [(e[0],F(0)),(e[1],F(0))]
    out=[]
    for mask in range(1,32):
        P=None
        for i,h in enumerate(seeds):
            if mask>>i&1:P=C.add(P,h)
        if P is None:continue
        halves=all_halves(P,e,C)
        if halves:
            out.append({'generator_mask':mask,'halves_x':[str(h[0]/C.d) for h in halves]})
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('curves',type=int);ap.add_argument('output');z=ap.parse_args()
    rows=[]
    for t,s in pell(z.curves):
        found=scan(t,s)
        if found:rows.append({'t':str(t),'s':str(s),'found':found})
    open(z.output,'w').write(json.dumps({'curves':z.curves,'witnesses':rows},indent=2)+'\n')
    print('curves',z.curves,'saturations',len(rows),'small witnesses',[(r['t'],r['found'][0]['generator_mask'],r['found'][0]['halves_x'][0]) for r in rows[:8]])
