"""Necessary common denominator condition and exhaustive rebasings for each surviving six-point set."""
from fractions import Fraction as F
import argparse,csv,gzip,json,math
from collections import defaultdict
from pathlib import Path

def gcd(a,b):
    return F(math.gcd(a.numerator,b.numerator),math.lcm(a.denominator,b.denominator))

def compute(coeffs,points,interval_cap=1000000,roots=None,minimum=6,affine_only=False):
    roots0=[F(-1,a) for a in coeffs] if roots is None else list(map(F,roots))
    ans=[]
    for pole in ([None] if affine_only else [None,*roots0]):
        if pole is None:
            rs=roots0;xs=points
        else:
            rs=[F(0),*[1/(r-pole) for r in roots0 if r!=pole]]
            xs={F(0),*[1/(x-pole) for x in points if x!=pole]}
        for sign in [1,-1]:
            roots=[sign*r for r in rs]; spread=max(roots)-min(roots); small=min(roots)
            vals=sorted(sign*x-small for x in xs if sign*x>max(roots))
            neighbors=[set() for _ in vals]
            parts=[(v.numerator,v.denominator) for v in vals]
            for i,(n,d) in enumerate(parts):
                for j in range(i):
                    m,e=parts[j]
                    # gcd(n/d,m/e)=gcd(n,m)*gcd(d,e)/(d*e).
                    # The integer comparison avoids constructing a Fraction per edge.
                    threshold=d*e*spread.numerator
                    if math.gcd(n,m)*math.gcd(d,e)*spread.denominator>threshold:
                        neighbors[j].add(i)
            nodecounts=[0]*(minimum+1);scanned=set();large=[];found={}
            def walk(choice,front,g):
                nodecounts[len(choice)]+=1
                if len(choice)==minimum:
                    if g in scanned:return
                    scanned.add(g)
                    lim=(g/spread).numerator//(g/spread).denominator
                    if lim>interval_cap:large.append(str(g));return
                    for n in range(1,lim+1):
                        q=small+g/n
                        if q<=max(roots):continue
                        ds=[q-r for r in roots]
                        delta=F(math.lcm(*(d.numerator for d in ds)),math.gcd(*(d.denominator for d in ds)))
                        a=tuple(sorted(int(delta/d) for d in ds))
                        # Require the new constant to be a rational square on the
                        # original curve, or check the model entirely by substitution.
                        witnesses=[]
                        for v in vals:
                            h=(v+small-q)/delta
                            if h>0 and h.denominator==1:
                                x=h.numerator; value=math.prod(k*x+1 for k in a)
                                if math.isqrt(value)**2==value:witnesses.append(x)
                        if len(witnesses)>=minimum:found[a]=witnesses
                    return
                if len(front)<minimum-len(choice):return
                for i in front:
                    ng=vals[i] if not choice else gcd(g,vals[i])
                    if ng>spread:walk(choice+[i],{j for j in front if j in neighbors[i]},ng)
            walk([],set(range(len(vals))),F(0))
            ans.append(dict(pole=str(pole),sign=sign,points=len(vals),edges=sum(map(len,neighbors)),nodes=nodecounts,distinct_gcd=len(scanned),unsearched_large=large,found=[{'coeffs':a,'x':x} for a,x in found.items()]))
    return {'original':coeffs,'charts':ans}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);args=p.parse_args();d=defaultdict(set)
    with gzip.open(args.input,'rt') as f:
        for r in csv.DictReader(f,delimiter='\t'):
            d[tuple(int(r[k]) for k in ['a','b','c'])].add(F(int(r['x_numerator']),int(r['x_denominator'])))
    report=[compute(a,pts) for a,pts in d.items()]
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print([(r['original'],[(c['edges'],c['nodes'][-1],len(c['found'])) for c in r['charts']]) for r in report])
