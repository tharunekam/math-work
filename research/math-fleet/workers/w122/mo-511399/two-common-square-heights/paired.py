"""Generate all coefficient neighbors carrying square factors at two specified heights."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,gzip,json,sys
from pell_fibers import factors,records

def pair(job):
    u,v,cutoff=job
    coeff=[]
    for U,V in records(u*v,v-u,factors(v-u),2*u*v*cutoff+u+v):
        a,r=divmod(U-u-v,2*u*v)
        if r or not 0<a<=cutoff:continue
        y=isqrt(1+a*u);z=isqrt(1+a*v)
        if y*y==1+a*u and z*z==1+a*v:coeff.append(a)
    rows=sorted(set(coeff))
    if cutoff<100000:
        assert rows==[a for a in range(1,cutoff+1) if isqrt(1+a*u)**2==1+a*u and isqrt(1+a*v)**2==1+a*v]
    return [u,v,rows]

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('max_height',type=int)
    ap.add_argument('max_coefficient',type=int)
    ap.add_argument('out',type=Path)
    ap.add_argument('--workers',default=2,type=int)
    opt=ap.parse_args()
    jobs=[(u,v,opt.max_coefficient) for u,v in combinations(range(1,opt.max_height+1),2)]
    count=Counter();all_coeff=set();upper=0
    with ProcessPoolExecutor(max_workers=opt.workers) as pool,gzip.open(opt.out,'wt') as fp:
        for u,v,coeff in pool.map(pair,jobs,chunksize=4):
            print(json.dumps([u,v,coeff],separators=(',',':')),file=fp)
            count[len(coeff)]+=1;all_coeff.update(coeff);upper+=len(coeff)*(len(coeff)-1)*(len(coeff)-2)//6
    print(dict(count),'distinct_coefficients',len(all_coeff),'raw_triples',upper)
