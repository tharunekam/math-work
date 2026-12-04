"""Compute the exact union size of the named finite residue searches using elementary generalized CRT."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import gzip,json,sys

def count(c):
    if c is None:return 0
    lo,hi,r,m=c
    if hi<lo:return 0
    first=lo+(r-lo)%m
    return max(0,(hi-first)//m+1)
def intersect(a,b):
    if a is None or b is None:return None
    lo,hi=max(a[0],b[0]),min(a[1],b[1])
    r,m=a[2:];s,n=b[2:];g=gcd(m,n)
    if lo>hi or (s-r)%g:return None
    q=n//g
    t=0 if q==1 else ((s-r)//g)*pow(m//g,-1,q)%q
    step=m*q
    return lo,hi,(r+m*t)%step,step

def audit(records):
    def final(name):
        rows=[json.loads(l) for l in records[name].splitlines()]
        z=rows[-1]
        assert z['whole_progression_checked']==count((z['lo'],z['hi'],z['residue'],z['modulus']))
        assert sum(z['histogram_clamped'])==z['whole_progression_checked'] and sum(z['histogram_clamped'][:3])==0
        return z
    def one(z):return (z['lo'],z['hi'],z['residue'],z['modulus'])
    base=[];parts={}
    for name in ['common','runnerup','thirdfamily','newthree']:
        group=[one(final(name+'-digest-'+s+'.jsonl')) for s in 'ABCD']
        for p,q in zip(group,group[1:]):assert p[1]+1==q[0] and p[2:]==q[2:]
        cl=(group[0][0],group[-1][1],*group[0][2:]);base.append(cl);parts[name]=count(cl)
    parents=base[:]
    overlap=[];held=0
    for i in range(1,17):
        c=one(final('ranked-exact-'+str(i).zfill(2)+'.jsonl'))
        n=count(c);held+=n
        ints=sum(count(intersect(c,p)) for p in parents)
        assert ints in (0,n)
        if ints:overlap.append([i,ints])
        else:base.append(c)
    parts['16_held_out_cells_before_subtraction']=held
    plateau=0
    for i in range(1,57):
        c=one(final('plateau-picked-'+str(i).zfill(3)+'.jsonl'))
        plateau+=count(c);base.append(c)
    parts['56_short_constant_eligibility_cells']=plateau
    for a,b in combinations(base,2):assert not count(intersect(a,b))
    base_total=sum(map(count,base))
    contracted=[one(final('constrained-'+k+'.jsonl')) for k in ['first','both','nine']]
    addition=0;cs=[]
    for k in range(1,4):
        for subset in combinations(range(3),k):
            c=contracted[subset[0]]
            for i in subset[1:]:c=intersect(c,contracted[i])
            n=count(c);covered=sum(count(intersect(c,b)) for b in base)
            assert 0<=covered<=n
            signed=(1 if k%2 else -1)*(n-covered);addition+=signed
            cs.append({'indices':subset,'intersection':n,'already_in_disjoint_base':covered,'signed_new':signed})
    return {'finite_interval':[parents[0][0],parents[0][1]],'minimum_proven_distinct_odd_prime_shifts':3,
            'exhaustive_outer_family_counts':parts,'held_out_cells_contained_in_newthree_parent':overlap,
            'disjoint_base_union':base_total,'three_mandatory_classes_inclusion_exclusion':cs,
            'additional_unique_from_three_mandatory_classes':addition,'total_distinct_integers':base_total+addition}
if __name__=='__main__':
    p=Path(sys.argv[1])
    if p.is_file():data=json.loads(gzip.decompress(p.read_bytes()))
    else:
        globs=['common-digest-?.jsonl','runnerup-digest-?.jsonl','thirdfamily-digest-?.jsonl','newthree-digest-?.jsonl','ranked-exact-*.jsonl','plateau-picked-*.jsonl','constrained-*.jsonl']
        data={f.name:f.read_text() for pat in globs for f in p.glob(pat)}
    print(json.dumps(audit(data),indent=2))
