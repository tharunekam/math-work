"""Exact checks supporting the quadratic-block identities and the all-q periodic proof."""
from fractions import Fraction as F
import json

def squared_mask(n):
    out=0
    while n:
        bit=n & -n
        out+=bit**2
        n-=bit
    return out

def discrepancy(n):
    return squared_mask(3*n)-6*squared_mask(n)-3*n*n

def valuation(n):
    if n==0: raise ValueError("zero")
    n=abs(n)
    return (n&-n).bit_length()-1

def normalized_mask(q):
    return (1+48*8**q)//7

def ones(x):
    return x.bit_count()

def main():
    assert discrepancy(7)==0
    valuation_tests=0
    for n in range(3,2**19,4):
        if n==7: continue
        assert valuation(discrepancy(n))==valuation(n-7)+1
        valuation_tests+=1
    b1=21+F(1280,1-64)
    b3=17+F(1024,1-64)
    C=b3-6*b1-3*F(1,7)**2
    assert C==F(-1504,441)
    A=47*((1<<42)-1)//441
    assert 441*A==47*((1<<42)-1) and A.bit_count()==23
    counts=[]
    last={}
    for q in range(1,1025):
        n=normalized_mask(q); m=(1<<(3*q+3))
        assert (7*n-1)%m==0 and n.bit_count()==2*q+3
        assert (3*n).bit_count()==q+3
        c=discrepancy(n)%m
        assert (441*c+1504)%m==0
        pc=ones(c); assert pc>=q
        if q<=14: counts.append(pc)
        if q>14: assert pc==last[(q-1)%14]+23
        last[(q-1)%14]=pc
    print(json.dumps({'integer_valuation_tests':valuation_tests,
        'exact_C':str(C),'word':A,'word_bits':42,'word_ones':23,'base_popcounts':counts,
        'direct_periodic_shape_checks':1024,'max_cardinality':2051},indent=2))

if __name__=='__main__': main()
