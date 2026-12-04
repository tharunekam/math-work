"""Exposed integer segments and upward crossings from enumerated ternary digits."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd

def sparse_costs(width):
    # Direct position expansion of both terminal choices. This uses no carries.
    states={0:{(0,0)}}
    for i in range(width):
        nxt={}
        for val,pairs in states.items():
            for digit in (-1,0,1):
                dst=nxt.setdefault(val+(digit<<i),set())
                dst.update((p+(digit>0),n+(digit<0)) for p,n in pairs)
        states=nxt
    top=1<<width
    for y in range(1,top):
        yield y,states[y]|{(p+1,n) for p,n in states[y-top]}

words=edges=diags=up=0
for width in range(1,14):
    for y, pairs in sparse_costs(width):
        words+=1
        # Only Pareto minima can be exposed by a strictly interior price.
        pareto=[]
        for p,n in sorted(pairs):
            if not pareto or n<pareto[-1][1]:
                pareto.append((p,n))
        prices={Q(0),Q(1)}
        for j,(p,n) in enumerate(pareto):
            for r,s in pareto[:j]:
                price=Q(s-n,(p-n)-(r-s))
                if 0<price<1:prices.add(price)
        vals={}
        for t in sorted(prices):
            A,B=t.numerator,t.denominator
            low=min(A*p+(B-A)*n for p,n in pairs)
            faces=sorted((p,n) for p,n in pairs if A*p+(B-A)*n==low)
            vals[t]=(Q(low,B),min(p-n for p,n in faces))
            if 0<t<1 and len(faces)>=2:
                x0,y0=faces[0];x1,y1=faces[-1];num=gcd(x1-x0,y0-y1)
                assert set(faces)=={(x0+k*(x1-x0)//num,y0+k*(y1-y0)//num) for k in range(num+1)}
                edges+=1
        M=max(v[0] for v in vals.values())
        R=min(max(p,n) for p,n in pairs)
        for m in range(2,width+1):
            crossings=sum(v==m and slope>0 for t,(v,slope) in vals.items() if 0<t<1)
            # A threshold can be crossed in the interior of a linear piece.
            keys=sorted(vals)
            crossings+=sum(vals[t][0]<m<vals[u][0] for t,u in zip(keys,keys[1:]))
            assert (R>m)==(M>m)==bool(crossings) and crossings<=1
            diags+=1;up+=crossings
print('words',words,'exposed nontrivial edges',edges,'integer budgets',diags,'upcrossings',up)
