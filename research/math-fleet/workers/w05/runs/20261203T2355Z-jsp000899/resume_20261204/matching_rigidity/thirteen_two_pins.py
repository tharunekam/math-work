"""Rational rank equalities in the last eleven-cycle with two separated leaves."""
from thirteen_leaf_ternary import classes,shapes

def candidates():
    (w,core,short,cov),= [(w,p,s,c) for w,p,s,c in shapes() if len(w)==11 and len(s)==1]
    gaps={core[i]:[(core[(i+5)%11]+j)%13 for j in range(w[i]+1)] for i in range(11)}
    centers={(short[0]+6+j)%13 for j in range(1,6)}
    start=(short[0]+6)%13
    for b,counts,rels in classes(w,core,short):
        assert not rels
        types=[]
        for i in range(13):
            l,r=sorted((b[i-1],b[i]))
            types.append((l,tuple(sorted(b[j] for j in gaps.get(i,()))),r))
        if len({b[(start+j)%13] for j in range(6)})==1 and len({types[i] for i in centers})==1:continue
        ts=set(types)
        keys={k:(k[0],k[2])+tuple(-sum(c>=a for c in k[1]) for a in range(3)) for k in ts}
        ts=sorted(ts,key=lambda k:(sum(keys[k]),k))
        prev={k:[a for a in ts if a!=k and all(i<=j for i,j in zip(keys[a],keys[k]))] for k in ts}
        def enumerate_ranks(pos,assigned):
            if pos==len(ts):
                top=next(k for k,v in assigned.items() if v==4)
                eqs=tuple((k,v-1 if v<4 else top) for k,v in assigned.items() if k!=top)
                yield eqs,b,counts
                return
            k=ts[pos];lo=max([2+k[2]]+[assigned[j]+1 for j in prev[k]])
            hi=3 if any(types[i]==k for i in centers) else 4
            for v in range(lo,hi+1):
                assigned[k]=v
                yield from enumerate_ranks(pos+1,assigned)
                del assigned[k]
        yield from enumerate_ranks(0,{})
