"""Finite checks of the rational-base translated-box comparison.
Small cases factor every comparison term, then test actual primitive edges.
Large cases verify the archimedean estimate by exact integer products only.
These checks do not replace the general proof or assert an asymptotic construction.
"""
from fractions import Fraction as F
from math import gcd, lcm, prod
from itertools import product, combinations
from collections import Counter
from sympy import factorint
import json


def height(w):
    return max(w.numerator,w.denominator)


def unit_difference(w):
    return w.numerator-w.denominator


def comparison(q,r,M,N,small=False,anchor=None):
    # Maximize height among four anchors; the proof only needs one pair.
    anchors=list(product((M,3*M//2),(N,3*N//2)))
    s,t=anchor or max(anchors,key=lambda a: height(q**a[0]*r**a[1]))
    u,v=(max(1,M//64),max(1,N//64)) if small else (M//64,N//64)
    I=[(s+i,t+j) for i in range(u+1) for j in range(v+1)]
    J=[(1+i,1+j) for i in range(u+1) for j in range(v+1)]
    W=[q**i*r**j for i,j in I]; V=[q**i*r**j for i,j in J]
    # P >= product of height ratios, because every W>corresponding V>1.
    P=prod(map(unit_difference,W)); Q=prod(map(unit_difference,V))
    H=prod(map(height,W)); G=prod(map(height,V))
    assert P*G>=Q*H
    if not small:
        # H/G >= exp(|I| L/32), verified without floating point.
        assert H**32 >= G**32 * (height(q)**M*height(r)**N)**len(I)
        assert len(I)*4096>=M*N
    return I,J,P,Q


def case_kind(p,q,r):
    if any(z.numerator%p==0 or z.denominator%p==0 for z in (q,r)):
        return 'nonunit-base'
    residues=[z.numerator*pow(z.denominator,-1,p)%p for z in (q,r)]
    if residues==[1,1]:return 'both-one'
    if all(x in (1,p-1) for x in residues):return 'signed'
    return 'ordinary'


def full(q,r,M,N,anchor=None):
    I,J,P,Q=comparison(q,r,M,N,True,anchor)
    val=Counter()
    for sign,box in ((1,I),(-1,J)):
        for s,t in box:
            for p,e in factorint(unit_difference(q**s*r**t)).items():
                val[int(p)]+=sign*int(e)
    pos={p:e for p,e in val.items() if e>0}
    assert F(P,Q)==F(prod(p**e for p,e in pos.items()),prod(p**(-e) for p,e in val.items() if e<0))
    W=[q**i*r**j for i in range(1,M+1) for j in range(1,N+1)]
    assert len(set(W))==M*N
    X=[(w+1)/(w-1) for w in W]
    den=lcm(*(x.denominator for x in X)); A=[int(x*den) for x in X]; g=gcd(*A);A=[a//g for a in A]
    assert gcd(*A)==1 and len(set(A))==M*N
    classes=Counter();witness={}
    for p,e in pos.items():
        if p==2:continue
        ij=next(((i,j) for i,j in combinations(range(len(A)),2) if (A[i]+A[j])%p==0),None)
        assert ij is not None,(q,r,M,N,p)
        kind=case_kind(p,q,r); classes[kind]+=1
        witness.setdefault(kind,{'prime':p,'edge_indices':list(ij),'net_valuation':e})
    return {'q':str(q),'r':str(r),'M':M,'N':N,'positive_primes':len(pos),'classes':dict(classes),'witnesses':witness,'box':I,'translated_box':J}

if __name__=='__main__':
    small=[(F(4,3),F(3,2),8,8),(F(3,2),F(5,3),8,9),(F(2),F(5),8,8),(F(4),F(7),8,8),(F(6,5),F(11,10),8,8),(F(9,8),F(10,9),8,8),(F(7,6),F(6,5),9,8),(F(5,4),F(3,2),8,10),(F(7,5),F(5,3),9,10),(F(2),F(3,2),8,11)]
    results=[full(*x) for x in small]
    results += [full(F(4,3),F(3,2),8,8,(12,12)),full(F(4,3),F(9,8),16,8,(20,10))]
    assert {kind for row in results for kind in row["classes"]}=={"nonunit-base","both-one","signed","ordinary"}
    large=[(F(4,3),F(3,2),128,128),(F(1001,1000),F(1003,1002),128,128),(F(2**30,2**30-1),F(3**10,3**10-1),128,257),(F(3,2),F(2**12,3**7),256,128),(F(7,5),F(5,3),128,1024)]
    # All large cases test mass on the chosen comparison boxes, not prime factorizations.
    big=[]
    for q,r,M,N in large:
        I,J,P,Q=comparison(q,r,M,N)
        big.append({'q':str(q),'r':str(r),'M':M,'N':N,'terms':len(I),'numerator_bits':P.bit_length(),'denominator_bits':Q.bit_length(),'exact_height_mass_pass':True})
    print(json.dumps({'small_complete':results,'large_height_only':big,'all_pass':True},indent=2))
