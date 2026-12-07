from itertools import combinations_with_replacement, combinations
from collections import Counter
import math,json


def poly_product(*groups):
    w={0:1}
    for group in groups:
        n=Counter()
        for a,x in w.items():
            for b,y in group.items():n[a+b]+=x*y
        w=n
    return w


def run(row):
    sums=[sum(t) for t in combinations_with_replacement(row,3)]
    assert len(sums)==len(set(sums))
    cases=0;gap_labels=0;triples=0
    for left_cut,right_start in combinations(range(1,len(row)),2):
        left={a:(-1)**i*(i%7+1) for i,a in enumerate(row[:left_cut])}
        right={a:(-1)**(i//2)*(i%5+1) for i,a in enumerate(row[right_start:])}
        for u,v in [(left,right),(right,left)]:
            v2=sum(x*x for x in v.values());u2=sum(x*x for x in u.values())
            raw=poly_product(v,v,u)
            assert sum(x*x for x in raw.values())==u2*(2*v2**2-sum(x**4 for x in v.values()))
            triples+=len(raw)
        g=poly_product(right,{-a:x for a,x in left.items()})
        assert len(g)==len(right)*len(left) and all(d>0 for d in g)
        assert sum(x*x for x in g.values())==sum(x*x for x in left.values())*sum(x*x for x in right.values())
        cases+=1;gap_labels+=len(g)
    return {'sites':len(row),'rank_colorings':cases,'summed_cross_labels':gap_labels,
            'summed_colored_triple_labels':triples}

def inner_checks():
    from fractions import Fraction as F
    from itertools import product
    def mult(a,b):
        return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def conv(a,b):
        out=[F(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):out[i+j]+=x*y
        return out
    def ev2(poly,z):
        v=(F(0),F(0))
        for x in reversed(poly):
            a,b=mult(v,z)
            v=(a+x,b)
        return v[0]**2+v[1]**2
    rational=0
    for b,alphas in product((1,3,8),[(F(1,3),),(F(-1,2),F(2,3)),(F(1,4),F(1,4),F(-1,5))]):
        outer=[F(1),F(1,7)]
        g=[F(0)]*b+[F(1),F(1,7)]
        for c in alphas:
            g=conv(g,[-c,1])
            outer=conv(outer,[1,-c])
        for rho,t in product((F(1,3),F(3,4),F(15,16)),[F(j,5) for j in range(-8,9)]):
            x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
            zr=(rho*x,rho*y)
            powers=[(F(1),F(0))]
            for _ in range(len(g)):powers.append(mult(powers[-1],(x,y)))
            poisson=sum(c*d*(rho**abs(i-j))*powers[abs(i-j)][0]
                        for i,c in enumerate(g) for j,d in enumerate(g))
            inside=rho**(2*b)
            for c in alphas:
                inside*=(rho*rho-2*c*rho*x+c*c)/(1-2*c*rho*x+c*c*rho*rho)
            assert ev2(g,zr)==inside*ev2(outer,zr)<=inside*poisson
            assert 0<=inside<=rho**(2*b)
            rational+=1
    def mass(x):
        k=x//1
        return F(k,2)+min(x-k,F(1,2))
    intervals=0
    for q,b in product(range(1,21),range(1,49)):
        for j in range(3*q):
            start=F(j,3*q)
            probability=F(q,b)*(mass(b*(start+F(1,q)))-mass(b*start))
            assert 12*b*b*(probability-F(1,2))**2 <= q*q
            intervals+=1
    return {'rational_blaschke_poisson_checks':rational,'exact_halfcircle_grid_checks':intervals}


print(json.dumps({'inner':inner_checks(),'examples':[run([0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]),
                             run([4**i for i in range(24)])],
                  'asymptotic_bayes_lower':'1/128'},indent=2))
