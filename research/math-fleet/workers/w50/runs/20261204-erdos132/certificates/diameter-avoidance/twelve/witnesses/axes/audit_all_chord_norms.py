"""Independent integer audit of every ordered pair of chart chords."""
from collections import Counter
from itertools import product
import json


def audit(chart):
    hept = chart == "hept"
    def constant(n):
        return n, 0, 0
    def add(x, y):
        return tuple(a+b for a,b in zip(x,y))
    def sub(x, y):
        return tuple(a-b for a,b in zip(x,y))
    def scale(n, x):
        return tuple(n*a for a in x)
    def step(x):
        a,b,c = x
        return (c,a-6*c,b+5*c) if hept else (0,0,0)
    def mul(x, y):
        return add(add(scale(x[0],y),scale(x[1],step(y))),scale(x[2],step(step(y))))
    def norm(x):
        if not hept:
            return x[0]
        a,b,c=x
        ta,tb,tc=step(x)
        ua,ub,uc=step(step(x))
        return a*(tb*uc-ub*tc)+ta*(ub*c-b*uc)+ua*(b*tc-tb*c)
    def perm(i):
        return 5-i if not hept and i in (2,3) else i
    values=[constant(1),(0,1,0),(1,-2,1)] if hept else list(map(constant,(1,4,3)))
    word=0x101021148a04a440 if hept else 0x2201490002440000
    def edge(i,j):
        a,b=sorted((perm(i),perm(j)))
        if a==b:
            return constant(0)
        return values[(word//8**(a*(13-a)//2+b-a-1))%8]
    counts=Counter()
    for i,j,k,l in product(range(7),repeat=4):
        d=sub(add(edge(i,l),edge(j,k)),add(edge(i,k),edge(j,l)))
        v=sub(mul(d,d),scale(4,mul(edge(i,j),edge(k,l))))
        n=norm(v)
        if v==constant(0):
            assert n==0
        elif hept:
            assert n==-7
        else:
            assert n in {-3,-12,-27,-48}
        counts[(v,n)]+=1
    return {"ordered_quadruples":sum(counts.values()),"rows":[[v,n,k] for (v,n),k in sorted(counts.items())]}


if __name__=="__main__":
    print(json.dumps({shape:audit(shape) for shape in ("hex","hept")},indent=2))
