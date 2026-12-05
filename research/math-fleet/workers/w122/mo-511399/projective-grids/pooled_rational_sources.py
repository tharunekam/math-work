"""Pool independent rational D(1) source catalogues to extend each marked triple."""
import argparse,json
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from rational_rectangles import configurations, rational_square, square

# Dujella, Rational Diophantine m-tuples, chapter 5.2.
SHARED=[
("15/14 -16/21 7/6","-1680/3481 -910/1083 624/847 -2925534221610/3772144724401 269287270560/208966922641 -288918935136/401994662167 201715143251025578282013360/191025652605458897388287161 -682169558073146933103328560/833143872544491452774840761 -28016255787642946981919458/45679215332619641097811101"),
("3/4 -12/25 -127500/151321","-2093/2500 72512/70225 -271859133/782320900 2387/2500 435252/469225 -38178413/37576900"),
("3/4 123/64 963963/222784","-2048/17161 -333333/3182656 265444352/35772361 15872/3721 -79373/498436 3434399232/2313706201")
]

def rat_source(H,path):
    vals=list(configurations(H,path))
    for i,(a,b) in enumerate(SHARED):
        A=tuple(map(F,a.split()));B=tuple(map(F,b.split()))
        assert all(rational_square(1+x*y) for x in A for y in B)
        vals.append(('Shared'+str(i+1),A,B))
    return vals

def pooled(H,path):
    sources=rat_source(H,path)
    pool=sorted({F(0)}|{x for label,core,extra in sources for x in core+extra})
    seen=set()
    triples=[]
    for label,core,extra in sources:
        for raw in combinations(core+extra,3):
            abc=tuple(sorted(raw))
            if abc in seen:continue
            seen.add(abc);triples.append((label,abc))
    factors={}
    ds=[n.denominator for n in pool]
    for coeff in sorted(set().union(*(abc for _,abc in triples))):
        a,b=coeff.as_integer_ratio()
        factors[coeff]=[b*(b*n.denominator+a*n.numerator) for n in pool]
    for label,abc in triples:
        a,b,c=map(factors.get,abc)
        positions=[i for i,(A,B,C,D) in enumerate(zip(a,b,c,ds))
                   if A>0 and B>0 and C>0 and square(A*B*C*D)]
        if len(positions)<5:continue
        marks=[pool[i] for i in positions]
        assert all(rational_square(prod(1+t*n for t in abc)) for n in marks)
        yield [label,[str(t) for t in abc],[str(x) for x in marks]]

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('height',type=int);p.add_argument('near_file',type=Path)
    a=p.parse_args()
    for r in pooled(a.height,a.near_file):
        print(json.dumps(r,separators=(',',':')),flush=True)
