"""Extend the complete subset search to seven Eisenstein digits U union {0}.
The global squared and area formulas are exactly those for hexagon_masks,
now evaluated on the 49 new labels. No anchored collision is assumed.
"""
from itertools import combinations,product
import sys
import hexagon_masks as H
from full_grid_strata import rank1
from triangle_hexagon import U,conj,mul,norm


def main():
    # In this fresh process all cached functions are empty.
    H.U=U+((0,0),)
    sites=tuple(product(range(7),repeat=2))
    forms=sorted({H.squared(p,q) for p,q in combinations(sites,2)})
    indices={v:i for i,v in enumerate(forms)}
    triples=sorted({H.normalize(H.triple(p,q,s)) for p,q,s in combinations(sites,3)})
    tindices={v:i for i,v in enumerate(triples)}
    print(len(forms),len(triples))
    for f in forms+triples:print(*f)
    print(*(indices[H.squared(p,q)] for p,q in combinations(sites,2)))
    print(*(tindices[H.normalize(H.triple(p,q,s))] for p,q,s in combinations(sites,3)))
    print(4,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1)
    eq=sorted({H.normal(p,q) for p,q in combinations(forms,2)}- {(1,0,0,0)})
    assert all(any(e[1:]) for e in eq)
    qs=set();seen=set();ir=0
    for p,q in combinations(sites,2):
        a,b=H.difference(p,q)
        if b==(0,0):continue
        u,v=mul(a,conj(b));qs.add(H.normalize((norm(b),-u,-v,norm(a))))
    for i,E in enumerate(eq):
        print(3,*sum(rank1(E),()))
        for F in eq[:i]:
            W=H.linekey(E,F)
            if W in seen or not any(W):continue
            seen.add(W);out=H.line(W)
            if out is None:continue
            if out[0]=='Q':qs.update(out[1])
            else:
                P,Q=out[1]
                assert H.dot(E,P)==H.dot(E,Q)==H.dot(F,P)==H.dot(F,Q)==0
                print(2,*P,*Q);ir+=1
    for P in sorted(qs):print(1,*P)
    print('forms',len(forms),'rank0',1,'planes',len(eq),'rank2_total',len(seen),'real_quadratic',ir,'rational_parameters',len(qs),file=sys.stderr)

if __name__=='__main__':main()
