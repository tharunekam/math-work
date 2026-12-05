"""Search the two published von Känel–Matschke S-integral point files, using rational arithmetic."""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, lcm, prod, isqrt
from pathlib import Path
import json, sys
D=Path(__file__).parent

def curves(path):
    label=coeff=None; points={}
    for line in path.read_text().splitlines():
        if line.startswith('# a-invariants:'):
            if label: yield label, coeff, points
            coeff=ast.literal_eval(line.split(':')[1]); points={}; label=None
        elif line.startswith('# Cremona label:'):
            label=line.split(':')[1].strip()
        elif line.startswith('('):
            x,y=map(F,line[1:-1].split(','))
            a1,a2,a3,a4,a6=coeff
            assert y*y+a1*x*y+a3*y==x*x*x+a2*x*x+a4*x+a6
            points[x]=abs(y+(a1*x+a3)/2)
    if label:yield label,coeff,points

def pool(xs, coeff):
    a1,a2,a3,a4,a6=coeff
    A=F(a1*a1+4*a2,4);B=F(2*a1*a3+4*a4,4);C=F(a3*a3+4*a6,4)
    xy=list(xs.items());out=dict(xs)
    for (x,y),(X,Y) in combinations_with_replacement(xy,2):
        if x==X:
            if not y:continue
            slopes=[(3*x*x+2*A*x+B)/(2*y)]
        else:
            slopes={(y-Y)/(x-X),(y+Y)/(x-X)}
        for m in slopes:
            z=m*m-A-x-X
            v=y+m*(z-x)
            assert v*v==z**3+A*z*z+B*z+C
            out[z]=abs(v)
    return out

def scan(numbers, roots):
    """For each marked origin and branch pole, take the finest possible lattice."""
    best=0; tested=0; winners={}; nat=0
    for pole in [None]+roots:
        ri=roots if pole is None else [F(0)]+[1/(x-pole) for x in roots if x!=pole]
        marks=sorted(x for x in numbers if x not in roots)
        if pole is not None:marks=sorted(1/(x-pole) for x in marks)
        # Integer scaled numerator coordinates. The input may contain fractions.
        den=lcm(*(x.denominator for x in (*marks,*ri)))
        R=[int(r*den) for r in ri];X=[int(x*den) for x in marks]
        for sign in (1,-1):
            es=sorted(sign*e for e in R)
            zs=sorted(sign*z for z in X if sign*z>es[-1]);seen=set(zs)
            for idx,u in enumerate(zs[:-1]):
                h=lcm(*(u-r for r in es))
                tested+=1
                if zs[-1]-u<h:continue
                qlimit=(zs[-1]-u)//h
                if qlimit<len(zs)-idx:
                    hits=[n for n in range(1,qlimit+1) if u+n*h in seen]
                else:
                    hits=[(v-u)//h for v in zs[idx+1:] if (v-u)%h==0]
                if not hits:continue
                cf=tuple(sorted(h//(u-e) for e in es))
                assert gcd(*cf)==1 and len(set(cf))==3
                for n in hits:
                    y2=prod(a*n+1 for a in cf);assert isqrt(y2)**2==y2
                nat+=len(hits);best=max(len(hits),best)
                winners.setdefault(cf,set()).update(hits)
    return best,tested,nat,winners

def main():
    models={};totals={};cons=[]
    for path in sorted(D.glob('sIntegralPoints__*.txt')):
        count=0; split=0; mc=0
        for label,cf,xs in curves(path):
            count+=1;roots=sorted(k for k,y in xs.items() if y==0)
            # For good integral models rational 2-torsion has x denominator 1 or 4.
            # Both source S-prime sets contain 2. Hence every rational finite branch is listed.
            if len(roots)!=3:continue
            split+=1;mc+=len(xs)
            _,merged=models.setdefault((label,cf),(roots,{}))
            for x,y in xs.items():assert x not in merged or merged[x]==y
            merged.update(xs)
        totals[path.name]={'curves_read':count,'fully_split_curves':split,'split_abscissae':mc}
    agg=Counter();best={};overall={}
    for (label,cf),(roots,xs) in models.items():
        expanded=pool(xs,cf);agg['source_distinct_x']+=len(xs);agg['pool_distinct_x']+=len(expanded);agg['curves']+=1
        for tag,points in [('original',xs),('secants',expanded)]:
            maxi,tested,nat,winners=scan(points,roots)
            agg[tag+'_origins_tested']+=tested;agg[tag+'_marks_verified']+=nat
            if maxi>best.get(tag,0):best[tag]=maxi
            for tpl,marks in winners.items():overall.setdefault(tpl,set()).update(marks)
        if any(len(ns)>=6 for ns in overall.values()):print('SIX!',[(k,sorted(v)) for k,v in overall.items() if len(v)>=6],flush=True)
    answer={'datasets':totals,'unique':dict(agg),'max_per_chart':best,'union_maximum':max((len(v) for v in overall.values()),default=0),'three_or_more':[{'abc':list(k),'witnesses':sorted(v)} for k,v in sorted(overall.items()) if len(v)>=3]}
    (D/'sintegral-result.json').write_text(json.dumps(answer,indent=2)+'\n');print(json.dumps({k:v for k,v in answer.items() if k!='three_or_more'}));print('Top:',sorted([(len(v),k,sorted(v)) for k,v in overall.items()],reverse=True)[:5])
if __name__=='__main__':main()
