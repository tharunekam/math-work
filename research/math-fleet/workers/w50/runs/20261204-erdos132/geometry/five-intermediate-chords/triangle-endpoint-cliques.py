"""Exact eight-hue metric and clique calculation on surviving rational endpoint phases."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import runpy

geometry=runpy.run_path(str(Path(__file__).with_name("triangle-real-pencil.py")))
pin_data=geometry["pin_data"]
norm=geometry["norm"]
dist=geometry["pair_distance"]


def rational_grade(chart, sign, poly):
    assert len(poly)==2 and poly[1]!=0
    u=Fraction(-poly[0],poly[1])
    return fixed_grade(chart,u,sign=sign)


def fixed_grade(chart, u, sign=None, v=None, count_rare=False):
    pins,old,vectors,axes,D=pin_data(u)
    if chart<20:
        i,j=divmod(chart,4)
        a,b=vectors[j]
        if sign is not None:
            offset=(sign*a,sign*b)
        else:
            rot=(1-3*v*v,2*v)
            divisor=1+3*v*v
            offset=((rot[0]*a-3*rot[1]*b)/divisor,(rot[1]*a+rot[0]*b)/divisor)
        seed=(pins[i][0]+offset[0],pins[i][1]+offset[1])
    else:
        a,b=axes[chart-20]
        seed=(v*a,v*b)
    marked=pins+[seed]
    palette=set(dist(p,q) for p,q in combinations(marked,2))
    assert 0 not in palette and len(palette) in (7,8) and norm(*seed)!=D*D
    frames=[pins[:3]] if len(palette)==8 else combinations(pins,3)
    extra=set()
    for p,q,r in frames:
        A,B=2*(q[0]-p[0]),6*(q[1]-p[1])
        C,F=2*(r[0]-p[0]),6*(r[1]-p[1])
        det=A*F-B*C
        assert det
        for a,b,c in product(palette,repeat=3):
            X=((a-b)*F-B*(a-c))/det
            Y=(A*(a-c)-(a-b)*C)/det
            site=(X,Y)
            if norm(X,Y)!=D*D and site not in marked and len(palette|{dist(site,t) for t in marked})<=8:
                extra.add(site)
    # A central site is the sole possible exception to three named spokes.
    center=(Fraction(0),Fraction(0))
    if center not in marked and len(palette|{dist(center,t) for t in marked})<=8:
        extra.add(center)
    pts=sorted(extra)
    best=[]
    if len(palette)==8:
        edges={i:{j for j in range(len(pts)) if j!=i and dist(pts[i],pts[j]) in palette} for i in range(len(pts))}
        def clique(chosen,candidates):
            nonlocal best
            if len(chosen)>len(best):
                best=chosen
            while len(chosen)+len(candidates)>len(best):
                i=min(candidates)
                candidates.remove(i)
                clique(chosen+[i],candidates & edges[i])
        clique([],set(edges))
    else:
        fresh=[{dist(p,t) for t in marked}-palette for p in pts]
        edges=[[dist(p,q) for q in pts[:i]] for i,p in enumerate(pts)]
        def visit(chosen,start,added):
            nonlocal best
            if len(chosen)>len(best):
                best=chosen
            for i in range(start,len(pts)):
                if len(chosen)+len(pts)-i<=len(best):
                    break
                more=added|fresh[i]|({edges[i][j] for j in chosen}-palette)
                if len(more)<=1:
                    visit(chosen+[i],i+1,more)
        visit([],0,set())
    frequencies={}
    violations=[]
    if count_rare:
        # Pair multiplicity is order-dependent. Grade every admissible subset
        # of order at least 17, including nonmaximal subsets.
        allpts=marked+pts
        initial=tuple(range(len(marked)))
        pairs=[[dist(p,q) for q in allpts[:i]] for i,p in enumerate(allpts)]
        from collections import Counter
        base=Counter(pairs[i][j] for j,i in combinations(initial,2))
        def grade_large(chosen,start,tally):
            if len(chosen)>=17:
                rare=sum(v<=len(chosen) for v in tally.values())
                key=(len(chosen),rare)
                frequencies[key]=frequencies.get(key,0)+1
                if rare<2:
                    violations.append(list(chosen))
            for i in range(start,len(allpts)):
                if len(chosen)+len(allpts)-i<17:
                    break
                nxt=tally.copy()
                nxt.update(pairs[i][j] for j in chosen)
                if len(nxt)<=8:
                    grade_large(chosen+(i,),i+1,nxt)
        grade_large(initial,len(marked),base)
    details=({"large_subsets_by_order_and_rare_count":[[a,b,c] for (a,b),c in sorted(frequencies.items())],
              "violations":violations} if count_rare else {})
    return dict(chart=chart,**({"sign":sign} if sign is not None else {"v":str(v)}),
                u=str(u),positions=len(pts),maximum=6+len(best),**details,
                witnesses=[[str(x),str(y)] for i in best for x,y in [pts[i]]])


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("supports")
    args=parser.parse_args()
    data=json.loads(Path(args.supports).read_text())
    assert {(q["chart"],q["sign"]) for q in data}=={(i,s) for i in range(20) for s in [-1,1]}
    assert all(q["words"]==512 and len(q["wild"])<10 for q in data)
    results=[rational_grade(q["chart"],q["sign"],a["phasePolynomial"]) for q in data for a in q["eligible"]]
    assert all(r["maximum"]<17 for r in results)
    print(json.dumps(results,separators=(",",":")))

