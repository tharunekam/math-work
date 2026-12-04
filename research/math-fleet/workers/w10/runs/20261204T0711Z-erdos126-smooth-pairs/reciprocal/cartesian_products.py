"""Direct product-grid and rank-two checks. Inputs are independent of output cliques."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import gcd,lcm,isqrt
from pathlib import Path
import json
from sympy import factorint,primerange

@lru_cache(None)
def prime_factors(n):
    return sorted(map(int,factorint(n).keys()))

def certify(ratios,possible):
    R=sorted(set(ratios));h=[(r+1)/(r-1) for r in R]
    den=lcm(*(f.denominator for f in h));intvals=[int(f*den) for f in h]
    g=gcd(*intvals);A=sorted(a//g for a in intvals)
    assert min(A)>0 and len(A)==len(set(A))
    support=set()
    for a,b in combinations(A,2):
        h=a+b
        for p in possible:
            if h%p==0:
                support.add(p)
                while h%p==0:h//=p
        assert h==1
    return A,sorted(support)

def geometric(m,q=2,r=3):
    K={2}
    for s in range(2,2*m+1):
        for t in range(2,2*m+1):K.update(prime_factors(q**s*r**t-1))
    ratios=[F(q**i*r**j) for i in range(1,m+1) for j in range(1,m+1)]
    A,S=certify(ratios,sorted(K))
    assert len(A)==m*m and all(s in K for s in S)
    return {"side_size":m,"size_of_each_product_side":2*m-1,"output_vertices":len(A),"actual_edge_support":S,"charged_primes":len(K),"largest_primitive_vertex_bits":max(A).bit_length()}

def selected(C,y,H,smooth):
    prods=sorted({i*j for i,j in combinations_with_replacement(C,2)})
    B=[i for i in range(max(C)+1,H+1) if all(smooth[i*i-p] for p in prods)]
    E={i:{j for j in B if i<j and all(smooth[i*j-p] for p in prods)} for i in B}
    best=();rich=0;nodes=0
    def grow(us,available,rat):
        nonlocal best,rich,nodes
        nodes+=1
        if len(rat)>rich:
            best=us;rich=len(rat)
        if len(rat)+len(available)*len(C)<=rich:return
        for j,v in enumerate(available):
            grow(us+(v,),[x for x in available[j+1:] if x in E[v]],rat|{F(v,c) for c in C})
    grow((),B,set())
    if best:
        A,ss=certify([F(v,c) for v in best for c in C],list(primerange(y+1)))
        assert len(A)==rich
    else:A=[];ss=[]
    return {"smooth_bound":y,"C":C,"integer_B_bound":H,"individually_eligible":len(B),"verified_search_nodes":nodes,"best_B":best,"quotient_count":rich,"integers":A,"actual_edge_support":ss}

def main():
    H=400
    sets=[[1,2],[1,3],[1,2,3],[1,2,4],[1,3,9],[1,3,5],[1,2,4,8],[1,2,3,4]]
    rows=[]
    for y in [19,29,37,53,79]:
        smooth=bytearray([1])*(H*H+1);smooth[0]=0
        for p in primerange(y+1,len(smooth)):
            smooth[p::p]=bytes(len(smooth[p::p]))
        for C in sets:rows.append(selected(C,y,H,smooth))
    geom=[geometric(m) for m in range(2,9)]
    out={"scope":"40 separately prescribed small product-difference rectangle searches optimize the distinct quotient count over B in the stated interval and the fixed C. The separate explicit rank-two family is measured at seven finite sizes. Neither experiment covers unrestricted inputs.","small":rows,"geometric":geom}
    Path(__file__).with_name('cartesian-products.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print([(y,max(r['quotient_count'] for r in rows if r['smooth_bound']==y)) for y in (19,29,37,53,79)])
    print([(g['side_size'],g['output_vertices'],g['charged_primes'],len(g['actual_edge_support'])) for g in geom])
if __name__=='__main__':main()
