"""Integer-only verification of an all-residue rough-shift certificate family.

The supplied directory contains either certificates partitioned by one fixed
modulus, or a certificate tree described by index.json. Only stdlib is used.
"""
from collections import Counter
import gzip
import json
from math import comb, gcd, isqrt, lcm
from pathlib import Path
import sys

def primes(limit):
    return [n for n in range(2,limit+1) if all(n%d for d in range(2,isqrt(n)+1))]

def shifts(bound):
    f=[]
    a,b=1,2
    while a<=bound-3:
        f.append(a)
        a,b=b,a+b
    c=[]
    t=1
    while (v:=comb(2*t,t)//(t+1))<=bound-3:
        c.append(v)
        t+=1
    return {a+b for a in f for b in c if a+b<=bound-3}

def check(directory,index_file=None):
    if directory.is_file():
        certs=json.loads(gzip.decompress(directory.read_bytes()) if directory.suffix==".gz" else directory.read_bytes())
        paths=[Path('entry-'+str(i)) for i in range(len(certs))]
    else:
        paths=sorted(directory.glob('residue-*.json'))
        certs=[json.loads(p.read_text()) for p in paths]
    if not certs:raise ValueError('no certificates')
    nmin=certs[0]['nmin'];limit=certs[0]['prime_limit']
    if nmin<5 or limit<2:raise ValueError('invalid global bounds')
    allowed=shifts(nmin);ps=primes(limit)
    period=lcm(*(c['modulus'] for c in certs))
    if period>1_000_000:raise ValueError('certificate covering period too large')
    covered=bytearray(period)
    bounds=[];max_shift=0
    details=[]
    for pth,c in zip(paths,certs):
        if c['nmin']!=nmin or c['prime_limit']!=limit:raise ValueError('mixed global parameters')
        mod,res=c['modulus'],c['residue']
        if type(mod)is not int or type(res)is not int or not 1<=mod<=period or not 0<=res<mod:
            raise ValueError('bad core')
        w=dict(c['weights'])
        if len(w)!=len(c['weights']) or not w:raise ValueError('duplicate or empty offsets')
        for x,v in w.items():
            if type(x)is not int or x not in allowed or type(v)is not int or v<1 or gcd(res-x,mod)!=1:
                raise ValueError('invalid shift, weight or congruence')
        max_shift=max(max_shift,max(w))
        mass=sum(w.values())
        maximum_covered=0
        for p in ps:
            if mod%p==0:continue
            bucket=Counter()
            for x,v in w.items():bucket[x%p]+=v
            maximum_covered+=max(bucket.values())
        margin=mass-maximum_covered
        if margin<=0:raise ValueError(f'nonpositive certificate {pth.name}')
        lower=(margin+max(w.values())-1)//max(w.values())
        bounds.append(lower)
        details.append((mod,res,lower))
        for value in range(res,period,mod):
            if covered[value]:raise ValueError('overlap')
            covered[value]=1
    if 0 in covered:raise ValueError('missing residue')
    indexed=None
    if index_file is not None:
        entries=json.loads(index_file.read_text())
        used={x for c in certs for x,_ in c['weights']}
        if len(used)!=len(entries) or {x for x,s,t in entries}!=used:
            raise ValueError('index file must include every distinct used shift exactly once')
        fs=[0,1]
        while fs[-1]<=nmin-3:fs.append(fs[-1]+fs[-2])
        for x,s,t in entries:
            if type(s)is not int or not 2<=s<len(fs) or type(t)is not int or not 1<=t<=nmin.bit_length() or fs[s]+comb(2*t,t)//(t+1)!=x:
                raise ValueError('wrong registered index witness')
        indexed=len(entries)
    return {'integer_only_verification':True,'explicit_index_witnesses_verified':indexed,'prime_limit':limit,'original_generation_nmin':nmin,
            'valid_from_n':max_shift+3,'full_cover_period':period,'certificate_count':len(paths),
            'all_classes_verified':True,'minimum_distinct_rough_residuals':min(bounds),
            'maximum_certified_class_lower_bound':max(bounds),
            'lower_bound_histogram':dict(sorted(Counter(bounds).items())),
            'minimum_attained_for':[(m,r) for m,r,b in details if b==min(bounds)]}
if __name__=='__main__':print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else None),indent=2))
