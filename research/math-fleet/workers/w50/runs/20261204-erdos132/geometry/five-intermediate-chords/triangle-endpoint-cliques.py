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
    pins,old,vectors,axes,D=pin_data(u)
    i,j=divmod(chart,4)
    a,b=vectors[j]
    seed=(pins[i][0]+sign*a,pins[i][1]+sign*b)
    marked=pins+[seed]
    palette=set(dist(p,q) for p,q in combinations(marked,2))
    assert 0 not in palette and len(palette)==8 and norm(*seed)!=D*D
    p,q,r=pins[:3]
    A,B=2*(q[0]-p[0]),6*(q[1]-p[1])
    C,F=2*(r[0]-p[0]),6*(r[1]-p[1])
    det=A*F-B*C
    assert det
    extra=set()
    for a,b,c in product(palette,repeat=3):
        X=((a-b)*F-B*(a-c))/det
        Y=(A*(a-c)-(a-b)*C)/det
        site=(X,Y)
        if norm(X,Y)!=D*D and site not in marked and all(dist(site,t) in palette for t in marked):
            extra.add(site)
    pts=sorted(extra)
    edges={i:{j for j in range(len(pts)) if j!=i and dist(pts[i],pts[j]) in palette} for i in range(len(pts))}
    best=[]
    def clique(chosen,candidates):
        nonlocal best
        if len(chosen)>len(best):
            best=chosen
        while len(chosen)+len(candidates)>len(best):
            v=min(candidates)
            candidates.remove(v)
            clique(chosen+[v],candidates & edges[v])
    clique([],set(edges))
    return dict(chart=chart,sign=sign,u=str(u),positions=len(pts),maximum=6+len(best),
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
