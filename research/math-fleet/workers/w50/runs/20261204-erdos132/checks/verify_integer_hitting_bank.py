"""Exact one-point arithmetic replay for a published homogeneous Gram identity.

After fixing the first variable to one, each integer slot exceeds the absolute
bound on the residual grid by more than the total degree.  See
IntegerHittingDescent and IntegerHittingSoundness for the general argument.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import math
import time
from pathlib import Path


def check(row, return_slots=False):
    n = row["n"]
    pattern = row["pattern"]
    k = max(pattern) + 1
    assert sorted(set(pattern)) == list(range(k)) and len(pattern) == n*(n-1)//2
    labels = [[k] * n for _ in range(n)]
    for (a,b), c in zip(itertools.combinations(range(n),2),pattern):
        labels[a][b] = labels[b][a] = c
    terms = row["terms"]
    degree = sum(e for _,e in row["product"])
    assert row["scale"] and all(e>0 and len(f) in (1,2) and
        all(0<=c<k for c in f) and len(f)==len(set(f)) for f,e in row["product"])
    prepared = []
    for base,rows,cols,coeffs in terms:
        assert all(0 <= i < n for i in (base,*rows,*cols))
        assert len(set(rows))==len(set(cols))==3 and base not in rows+cols
        assert all(len(exps)==k and all(e>=0 for e in exps) and sum(exps)+3==degree
                   for _,exps in coeffs)
        entries = [(labels[base][r], labels[base][c], labels[r][c]) for r in rows for c in cols]
        monomials = [(c,[(i,e) for i,e in enumerate(exps) if e]) for c,exps in coeffs]
        prepared.append((entries,monomials))

    def evaluation(x, signed):
        left = row["scale"] if signed else abs(row["scale"])
        for f,e in row["product"]:
            value=x[f[0]]
            if len(f)==2:
                value=value-x[f[1]] if signed else value+x[f[1]]
            left *= value**e
        right=0
        xx=[*x,0]
        for entries,coeffs in prepared:
            if signed:
                a,b,c,d,e,f,g,h,i=(xx[r]+xx[s]-xx[t] for r,s,t in entries)
                det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
            else:
                a,b,c,d,e,f,g,h,i=(xx[r]+xx[s]+xx[t] for r,s,t in entries)
                det=a*(e*i+f*h)+b*(d*i+f*g)+c*(d*h+e*g)
            multiplier=sum((v if signed else abs(v))*math.prod(x[j]**e for j,e in powers)
                           for v,powers in coeffs)
            right+=multiplier*det
        return left-right if signed else left+right

    slots=[1]
    for j in range(1,k):
        bound=evaluation(slots+[degree]*(k-j),False)
        slots.append(1+degree+bound)
    assert evaluation(slots,True)==0
    if return_slots:
        return slots[1:]
    return max(s.bit_length() for s in slots),degree


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("bank",type=Path)
    ap.add_argument("sites",type=int)
    ap.add_argument("colours",type=int)
    ap.add_argument("result",type=Path)
    ap.add_argument("--limit",type=int)
    a=ap.parse_args()
    start=time.monotonic()
    rows=0
    histogram={}
    maximum=0
    hashfile=hashlib.sha256()
    dataset=hashlib.sha256()
    with a.bank.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            hashfile.update(block)
    opener=gzip.open if a.bank.suffix==".gz" else open
    with opener(a.bank,"rb") as f:
        for line in f:
            row=json.loads(line)
            if row["n"]!=a.sites or max(row["pattern"])+1!=a.colours:
                continue
            bits,d=check(row)
            rows+=1; histogram[d]=histogram.get(d,0)+1;maximum=max(maximum,bits)
            dataset.update(line)
            if rows%1000==0:
                print(f"{rows} identities; {time.monotonic()-start:.1f}s",flush=True)
            if a.limit and rows>=a.limit:
                break
    assert rows and (a.limit is None or a.limit==rows)
    result={"bank":a.bank.name,"bank_sha256":hashfile.hexdigest(),"sites":a.sites,
            "colours":a.colours,"exact_identities_checked":rows,
            "selected_json_lines_sha256":dataset.hexdigest(),"degree_histogram":histogram,
            "largest_slot_bits":maximum,"wall_seconds":round(time.monotonic()-start,3),
            "verifier":"Python exact signed integer arithmetic","kernel_receipt":False}
    a.result.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)

if __name__=="__main__":
    main()
