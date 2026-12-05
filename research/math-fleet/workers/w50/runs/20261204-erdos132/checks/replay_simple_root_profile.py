from fractions import Fraction as Q
from itertools import combinations
import json

def sign(a,b,t):
    if not a: return (b>0)-(b<0)
    if not b or (a>0)==(b>0): return (a>0)-(a<0)
    s=a*a-b*b*t
    return ((a>0)-(a<0))*((s>0)-(s<0))

def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def square(x,t): return x[0]*x[0]+t*x[1]*x[1],2*x[0]*x[1]

def profile(t,points):
    values=[(Q(0),Q(0))]
    for p,q in combinations(points,2):
        d=add(square(sub(p[0],q[0]),t),square(sub(p[1],q[1]),t))
        assert sign(*d,t)>0
        values.append(d)
    return tuple(sign(*sub(x,y),t) for x,y in combinations(values,2))

def main():
    cases=comparisons=0
    for n in range(2,14):
        t=Q(n*n+1)
        for a in range(1,8):
            for b in range(1,8):
                p=[((Q(0),Q(0)),(Q(0),Q(0))),
                   ((Q(a),Q(0)),(Q(0),Q(0))),
                   ((Q(0),Q(0)),(Q(0),Q(b))),
                   ((Q(a),Q(0)),(Q(0),Q(b))),
                   ((Q(a,2),Q(0)),(Q(0),Q(b,2))),
                   ((Q(-1),Q(0)),(Q(1),Q(1)))]
                expected=profile(t,p)
                ds=[(Q(0),Q(0),Q(0))]
                for x,y in combinations(p,2):
                    u,v=sub(x[0],y[0]),sub(x[1],y[1])
                    ds.append((u[0]**2+v[0]**2,u[1]**2+v[1]**2,2*(u[0]*u[1]+v[0]*v[1])))
                if not all(s!=0 or x==y for s,(x,y) in zip(expected,combinations(ds,2))):
                    continue
                for k in range(1,9):
                    for direction in (-1,1):
                        delta=Q(direction,2**k)
                        for _ in range(80):
                            q=t+delta
                            if q>0 and profile(q,p)==expected: break
                            delta/=2
                        else: raise AssertionError('failed to specialize')
                        lo,hi=Q(n),Q(n+1)
                        assert lo*lo<q<hi*hi
                        cases+=1
                        comparisons+=len(expected)
    print(json.dumps({'specializations':cases,'exact_pair_comparisons':comparisons,
        'scope':'quadratic positive-root rational specializations with persistent distance identities'},sort_keys=True))

if __name__=='__main__': main()
