"""One antipodal inner pair and eight vertices of two concentric squares.

The unit directions are {i^k, i^k w²:k=0..3}; w=(1+it)/(1-it).
We omit the regular octagon and coincident-square cases (Im(w^8)=0).
"""
from collections import Counter
from itertools import combinations,permutations
import json
from sympy import oo
from ap_gcd import (
    ZERO, ONE, D, DPOW, add, sub, scale, rotate, norm, det, word, irreducible,
)


def proj(p,q):return p[0]*q[0]+p[1]*q[1]


def normalized_ratio(n,q):
    g=n.gcd(q)
    n,q=n.exquo(g),q.exquo(g)
    if q.LC()<0:n,q=-n,-q
    return n,q


def main():
    G=DPOW[3]
    h=[rotate(v,k) for v in ((DPOW[2],ZERO),word(2)) for k in range(4)]
    # h has denominator D². The old squared lengths have denominator D^4;
    # simplify to the common projection denominator G=D³.
    old=sorted({norm(sub(p,q)).exquo(D) for p,q in combinations(h,2)},key=str)
    assert len(old)==6
    excluded=irreducible(D)|irreducible(word(8)[1]); output=[]
    axes=[('first_diagonal',(D,D),2),('mixed_even',word(1),1),
          ('mixed_odd',add(word(1),rotate(word(1),1)),2)]
    for name,axis,c in axes:
        assert norm(axis)==c*DPOW[2]
        projections=sorted({2*proj(axis,v) for v in h},key=str)
        raw=[];stats=Counter();hits=[]
        for u,v in combinations(projections,2):
            for a,b in permutations(old,2):
                n,q=normalized_ratio(a-b,v-u)
                raw.append((n,q,u,a))
        # A single r can come from several disjoint pairs, each on different
        # exceptional t. Keep all (r,old quadratic) options for each ratio.
        templates={}
        for n,q,u,a in raw:
            F=G*(q*q+c*n*n)-n*q*u-a*q*q
            templates.setdefault((n,q),set()).add(F)
        for (n,q),options in templates.items():
            qq=q*q;nn=n*n;nq=n*q
            if (c*nn-qq).is_zero:continue
            if any(det(axis,v).is_zero for v in h):continue
            vals=set(a*qq for a in old)
            vals.update(G*(qq+c*nn)-nq*u for u in projections)
            vals.add(4*c*nn*G)
            residues=set()
            if any(f.is_zero for f in options):
                stats['identical_matching_quadratic']+=1
                if len(vals)<=7:
                    hits.append({'generic':True,'n':str(n.as_expr()),'q':str(q.as_expr())});continue
                selected=sorted(vals,key=str)[:8]
                for a,b in combinations(selected,2):residues.update(irreducible(a-b))
            else:
                for f in options:residues.update(irreducible(f))
            residues.difference_update(excluded)
            for g in residues:
                stats['ratio_factor_tests']+=1
                if q.rem(g).is_zero or n.rem(g).is_zero or (c*nn-qq).rem(g).is_zero:continue
                if any(det(axis,v).rem(g).is_zero for v in h):continue
                if len({x.rem(g) for x in vals})>7:continue
                if not g.count_roots(-oo,oo):continue
                hits.append({'factor':str(g.as_expr()),'n':str(n.as_expr()),'q':str(q.as_expr())})
        output.append({'axis':name,'projections':len(projections),'raw_pairs':len(raw),
                       'distinct_ratios':len(templates),'stats':stats,'remaining':hits})
    print(json.dumps(output,sort_keys=True))


if __name__=='__main__':main()
