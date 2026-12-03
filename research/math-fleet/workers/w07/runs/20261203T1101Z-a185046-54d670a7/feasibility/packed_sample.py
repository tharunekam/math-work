from pathlib import Path
from math import isqrt
import time,json
p=Path(__file__).resolve().parent
ps=[int(row.split()[0]) for row in (p/'by-prime.tsv').read_text().splitlines()[1:] if int(row.split()[1]) and int(row.split()[0])<=1501]
B=65536;full=(1<<B)-1; D=isqrt((max(ps)**3-1)//2)
ispr=bytearray([1])*(D+1);ispr[:2]=b'\x00\x00'
for z in range(2,isqrt(D)+1):
    if ispr[z]:ispr[z*z::z]=b'\x00'*len(ispr[z*z::z])
divs=[d for d in range(2,D+1) if ispr[d]]
t0=time.monotonic();base={d:((1<<(d*((B+d-1)//d)))-1)//((1<<d)-1) for d in divs}
setup=time.monotonic()-t0
def sample(i0):
    t=time.monotonic();cover=0;result=[];ops=0;seen=0
    for z in ps:
        top=(z**3-1)//2-i0
        if top<2:continue
        killed=0
        for d in divs:
            edge=top-d*d
            if edge<0:break
            residue=top%d
            bad=base[d]<<residue
            if edge<B-1:bad&=(1<<(edge+1))-1
            killed|=bad
            ops+=1
        possible=(full^ (killed&full))
        if top-1<B:possible&=(1<<(top-1))-1
        cover|=possible;seen+=1
        if z in (1009,1499):result.append(dict(p=z,missing=B-cover.bit_count(),sieve_operations=ops,seconds=round(time.monotonic()-t,3)))
    return dict(first_index=i0,length=B,eligible_primes=seen,measured=result,final_missing=B-cover.bit_count(),seconds=round(time.monotonic()-t,3))
arr=[sample(0),sample(1230000),sample(2434465)]
tail=[tuple(map(int,l.split())) for l in (p/'sparse-tail.tsv').read_text().splitlines()[1:]]
cubes={(c**3-1)//2 for c in range(1,173,2)}
for x in arr:
    low=x['first_index'];hi=low+B
    missing=sum(low<=(m-1)//2<hi and z>1501 for m,z,q in tail)
    expected_min=missing
    assert expected_min<=x['final_missing']<=expected_min+sum(low<=v<hi for v in cubes)
result={'purpose':'Ordinary fixed-width predicate replay on three 65,536-bit windows only. Concrete Lean performance has not been measured.', 'base_precompute_seconds':round(setup,3),'stride_table_cells':len(base),'windows':arr}
(p/'packed-sample.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
