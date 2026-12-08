"""Exact short-polynomial certificates for divisors of a primitive Lucas number in a prescribed class."""
import argparse
import hashlib
import json
from collections import Counter
from math import comb, gcd, isqrt
from pathlib import Path
from time import monotonic
from flint import fmpz_mat, fmpz_poly

def certify_interval(n, m, residue, lower, upper, h, length):
    # M is a unit modulo n and hence modulo every divisor under consideration.
    assert 1<=residue<m and gcd(m,n)==1 and gcd(residue,m)==1
    assert 1<=lower<=upper and 1<=h<length
    X=upper//m
    if not X:
        return ([residue] if lower<=residue<=upper and n%residue==0 else []), "direct", "0"
    W=length*(length-1)
    assert length**length*2**(W//2)*n**(h*(h+1))*X**W < lower**(2*h*length)
    c=residue*pow(m,-1,n)%n
    if c>n//2:c-=n
    scales=[X**k for k in range(length)]
    base=[]
    for row in range(length):
        degree=min(row,h);shift=max(0,row-h)
        raw=[0]*length
        for j in range(degree+1):
            k=j+shift;raw[k]=comb(degree,j)*c**(degree-j)*n**(h-degree)*scales[k]
        base.append(raw)
    matrix=fmpz_mat(base)
    reduced,transform=matrix.lll(transform=True)
    assert transform*matrix==reduced
    polys=[]
    max_norm=lower**h
    for i in range(length):
        row=[int(reduced[i,j]) for j in range(length)]
        norm=sum(abs(x) for x in row)
        if norm>=max_norm:continue
        assert norm>0 and all(v%w==0 for v,w in zip(row,scales))
        coeff=[v//w for v,w in zip(row,scales)]
        content=0
        for a in coeff:content=gcd(content,a)
        assert content>0
        polys.append([a//content for a in coeff])
    assert polys,"determinant gave no certifiably short vector"
    digest=hashlib.sha256(json.dumps(polys,separators=(",",":")).encode()).hexdigest()
    # A common integer zero must reduce to a common zero modulo each small prime.
    for prime in [2,3,5,7,11,13,17,19,23,29,31,37,41]:
        surviving=set(range(prime))
        for coeff in polys:
            def value(x):
                result=0
                for a in reversed(coeff):result=(result*x+a)%prime
                return result
            surviving={x for x in surviving if value(x)==0}
            if not surviving:return [],"mod-"+str(prime),digest
    common=fmpz_poly(polys[0])
    for coeff in polys[1:]:
        common=common.gcd(fmpz_poly(coeff))
        if common.degree()==0:return [],"constant-gcd",digest
    hits=[]
    for root,_ in common.roots():
        x=int(root);d=residue+m*x
        if x>=0 and lower<=d<=upper and n%d==0:hits.append(d)
    return sorted(set(hits)),"integer-roots",digest

def positive_control():
    p=2**107-1;q=2**127-1;n=p*q;m=2**75
    found,_,_=certify_interval(n,m,p%m,p//2,2*p,3,7)
    assert found==[p],"failed to recover the planted nontrivial divisor"
    got,_,_=certify_interval(n,m,1,p//2,2*p,3,7)
    assert got==[]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--start",type=int,required=True)
    parser.add_argument("--count",type=int,required=True)
    parser.add_argument("--stride",type=int,default=1)
    parser.add_argument("--output",required=True)
    args=parser.parse_args()
    positive_control()
    base=Path(__file__).resolve().parent
    obj=json.loads((base/"1119-single-orbit-lattice-plan.json").read_text())
    n=int(obj["subject"]);m=int(obj["census"]["modulus"]);period=obj["census"]["period"]
    assert obj["census"]["coset_representatives"]==["1"] and obj["complete"] and int(obj["target"])==isqrt(n)
    assert 0<=args.start<period and args.count>0 and args.stride>0
    methods=Counter(); cells=[];digest=hashlib.sha256();start=monotonic()
    for exponent in range(args.start,min(period,args.start+args.count*args.stride),args.stride):
        r=pow(n,exponent,m);assert r==1 or n%r!=0
        end=m-1;row_hash=hashlib.sha256()
        for spec in obj["intervals"]:
            lo=int(spec["lower"]);hi=int(spec["upper"]);assert lo==end+1
            hits,method,sha=certify_interval(n,m,r,lo,hi,spec["multiplicity"],spec["dimension"])
            assert not hits,(exponent,hits)
            row_hash.update((method+":"+sha+"\n").encode());methods[method]+=1;end=hi
        assert end==isqrt(n)
        key=row_hash.hexdigest();cells.append([exponent,key]);digest.update((str(exponent)+":"+key+"\n").encode())
    out={"classes":len(cells),"intervals_per_class":len(obj["intervals"]),"begin":args.start,"stride":args.stride,
         "positive_control":"recovered 2^107-1 as an actual divisor", "methods":dict(methods),
         "cells":cells,"sha256":digest.hexdigest(),"seconds":round(monotonic()-start,3),"hits":[]}
    Path(args.output).write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(json.dumps({k:v for k,v in out.items() if k!="cells"}),flush=True)

if __name__=="__main__":main()
