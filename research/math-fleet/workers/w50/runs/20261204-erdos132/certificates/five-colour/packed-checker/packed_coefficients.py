"""Exact, single-evaluation coefficient test for a signed five-colour Gram certificate."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement
from math import prod
import argparse
import gzip
import json
from pathlib import Path
from time import monotonic

WEIGHTS={3:(0,1,15,18,23),4:(0,1,24,37,41),5:(0,1,16,66,72)}
for d,h in WEIGHTS.items():
    keys=[sum(t) for t in combinations_with_replacement(h,d)]
    assert len(set(keys))==len(keys)
def check(row):
    n=row["n"]; word=row["pattern"]
    assert len(word)==n*(n-1)//2 and set(word)==set(range(5))
    degree=sum(power for labels,power in row["product"])
    weights=WEIGHTS[degree]
    scale=row["scale"]
    assert scale!=0
    left_bound=abs(scale)
    for labels,powr in row["product"]:
        assert 1<=len(labels)<=2 and all(0<=x<5 for x in labels) and powr>=1
        assert len(labels)==1 or labels[0]!=labels[1]
        left_bound*=len(labels)**powr
    coefficient_mass=left_bound
    for _,_,_,poly in row["terms"]:
        for coeff,exps in poly:
            assert len(exps)==5 and all(x>=0 for x in exps) and sum(exps)+3==degree
            coefficient_mass+=162*abs(coeff)
    bits=max(1,coefficient_mass.bit_length())
    # b=2**bits strictly exceeds the absolute coefficient mass bound.
    X=[1<<(bits*e) for e in weights]
    left=scale
    for labels,e in row["product"]:
        a=X[labels[0]] if len(labels)==1 else X[labels[0]]-X[labels[1]]
        left*=a**e
    M=[[0]*n for _ in range(n)]
    off=0
    for i in range(n):
        for j in range(i+1,n):
            M[i][j]=M[j][i]=X[word[off]]
            off+=1
    right=0
    for base,rows,cols,poly in row["terms"]:
        assert len(rows)==len(cols)==3 and all(0<=i<n for i in (base,*rows,*cols))
        G=[[M[base][i]+M[base][j]-M[i][j] for j in cols] for i in rows]
        a,b,c=G[0];d,e,f=G[1];g,h,i=G[2]
        det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
        multiplier=sum(coef<<(bits*sum(a*b for a,b in zip(weights,powv))) for coef,powv in poly)
        right+=multiplier*det
    if left!=right: raise ValueError('packed coefficient residual is nonzero')
    return degree,bits,max(left.bit_length(),abs(right).bit_length(),bits*degree*weights[-1])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path);p.add_argument("sites",type=int)
    p.add_argument("expected",type=int);p.add_argument("digest")
    p.add_argument("output",type=Path)
    a=p.parse_args()
    with a.input.open("rb") as f:
        import hashlib
        assert hashlib.file_digest(f,"sha256").hexdigest()==a.digest
    open_bank=gzip.open if a.input.suffix==".gz" else open
    selected=sha256();counts=Counter();max_bits=0;max_input=0;start=monotonic()
    with open_bank(a.input,"rb") as f:
        for line in f:
            row=json.loads(line)
            if row["n"]!=a.sites or max(row["pattern"])+1!=5:continue
            d,b,span=check(row);counts[d]+=1;max_bits=max(max_bits,b);max_input=max(max_input,span);selected.update(line)
    assert sum(counts.values())==a.expected
    out={"verdict":"PASS_BOUNDED_BASE_EXACT_EVALUATION","sites":a.sites,"rows":sum(counts.values()),
         "input_sha256":a.digest,"selected_lines_sha256":selected.hexdigest(),"degree_histogram":counts,
         "weights":WEIGHTS,"max_radix_bits":max_bits,"max_indexed_bit_position_or_side_bits":max_input,
         "elapsed_seconds":round(monotonic()-start,3),"lean_receipt":False}
    a.output.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8");print(json.dumps(out),flush=True)
if __name__=="__main__":main()
