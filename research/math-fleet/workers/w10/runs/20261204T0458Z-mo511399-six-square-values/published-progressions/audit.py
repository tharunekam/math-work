"""Check the Huff-to-cubic map and the discarded pair inequalities independently."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm,prod,isqrt
from pathlib import Path
import hashlib,json

D=Path(__file__).resolve().parent
def qroot(z):
    assert z>=0
    f=F(isqrt(z.numerator),isqrt(z.denominator))
    assert f*f==z
    return f
def check_graph(points,roots,expected):
    stats=[]
    for pole in [None,*roots]:
        rs=roots if pole is None else [F(0),*[1/(r-pole) for r in roots if r!=pole]]
        xs=points if pole is None else {F(0),*[1/(x-pole) for x in points if x!=pole]}
        for sign in [1,-1]:
            lo=min(sign*r for r in rs);hi=max(sign*r for r in rs)
            rat=[]
            for x,y in combinations([sign*x-lo for x in xs if sign*x>hi],2):
                scale=lcm(x.denominator,y.denominator)
                g=F(gcd(int(scale*x),int(scale*y)),scale)
                rat.append(g/(hi-lo))
            n=sum(f>1 for f in rat)
            i=len(stats)
            if expected:
                assert n==expected[i]['edges'] and len(expected[i]['unsearched_large'])==0
            stats.append(dict(pole=str(pole),sign=sign,pairs=len(rat),edges=n,max_gcd_over_width=str(max(rat,default=F(0)))))
    return stats
def audit():
    inp=json.loads((D/'huff.json').read_text())
    journals=[]
    for cell in inp:
        if 'roots' not in cell:continue
        a,b=map(F,cell['verified_parameters']);roots=list(map(F,cell['roots']))
        pts=set(roots);absc=set()
        for mark in cell['direct']:
            x=mark['huff_x']
            ys=[F(y) for y in [(-1+b*x*x+z)/(2*a*x) for z in [F(mark['z_abs']),-F(mark['z_abs'])]]]
            assert len(set(ys))==2
            for (xx,yy),y in zip(mark['weierstrass_points'],ys[::-1]):
                X,Y=map(F,[xx,yy])
                assert x*(a*y*y-1)==y*(b*x*x-1)
                assert X==2*(2+2*a*x*y-b*x*x)/(x*x)
                assert Y*Y==prod(X-r for r in roots)
                absc.add(X);pts.add(X)
                for r in roots:
                    rp=[t for t in roots if t!=r]
                    # Closed x-coordinate formula for adding (r,0).
                    tx=r+(r-rp[0])*(r-rp[1])/(X-r)
                    pts.add(tx)
            assert len(absc)==2*x
        assert pts==set(map(F,cell['torsion_closed_x']))
        stats=check_graph(pts,roots,cell['normalization']['charts'])
        assert all(s['edges']==0 for s in stats)
        assert len(pts)==23
        journals.append(dict(row=cell['table'],points=len(pts),direct=len(absc),unique_j=cell['j'],
                             lower=cell['conductor_lower_bound'],charts=stats))
    assert len(set(z['unique_j'] for z in journals))==len(journals)==5
    # Positive control for exactly the graph inequality used above.
    abc=(1,2,53);marks=(1,8,12,25);q=prod(abc)
    e=list(sorted(F(-q,a)for a in abc));known={F(q*x)for x in marks}
    for x in known:qroot(prod(x-r for r in e))
    check=check_graph(known,e,None);assert check[0]['edges']==6
    result=dict(table_rows=len(inp),unique_full_split_models=len(journals),huff_x=tuple(range(-5,6)),
                cases=journals,positive_control=dict(abc=abc,marks=marks,identity_chart_edges=check[0]['edges']))
    (D/'audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print([(r['row'],r['direct'],r['points'],max(F(c['max_gcd_over_width']) for c in r['charts']))for r in journals])
if __name__=='__main__':audit()
