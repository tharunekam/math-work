"""Independently check every literal survivor/rank query in the two-cut Lean source."""
from pathlib import Path
import collections
import datetime
import hashlib
import json
import math
import re
import sys
import time

width = 262144
p = Path(__file__).resolve().parent
scope = json.loads((p / "slope19-scope.json").read_text())
physical = (p / scope["target"]).read_bytes()
assert hashlib.sha256(physical).hexdigest() == scope["source_sha256"]
s = physical.decode()
prefix = s.split("namespace W854.SingleRank18\n",1)[1].split("end W854.SingleRank18",1)[0]
suffix = s.split("namespace W854.LastRank19\n",1)[1].split("end W854.LastRank19",1)[0]
checks = collections.defaultdict(list)
records = collections.Counter()

def rank_expect(n, value, kind):
    checks[(n + 1) // 2].append((value, kind))  # all endpoints are at least 2, including 2N
    records[kind] += 1

def fc(n, value, cut, kind):
    if n == 0:
        assert value == 0
        return
    assert n * 2 > cut
    nprime = 1802 if cut == 15430 else 2700
    checks[n].append((value + nprime - 1, kind))
    records[kind] += 1

for group,cut,offset,expected_n in [(prefix,15430,0,454),(suffix,24299,119013376,672)]:
    totals = {int(i):(int(n),int(c)) for i,n,c in re.findall(r"^theorem boundary(\d+) : Fc "+str(cut)+r" (\d+) = (\d+) :=",group,re.M)}
    assert len(totals) == expected_n + 1
    q = {int(i):[(int(a),int(v)) for a,v in re.findall(r"\((\d+),(\d+)\)",qv)] for i,qv in re.findall(r"^def q(\d+) : List \(ℕ × ℕ\) := (\[[^\n]*\])",group,re.M)}
    found = set()
    for i,b,end in re.findall(r"^private noncomputable def sealed(\d+) : PLift \(FullBlock \d+ (\d+) (\d+)\)",group,re.M):
        i=int(i);b=int(b);end=int(end)
        assert totals[i] == (offset+i*width,b) and totals[i+1] == (offset+(i+1)*width,end)
        fc(offset+(i+1)*width, end, cut, "singleton block")
        found.add(i)
    for i,n,b,qi in re.findall(r"^private noncomputable def sealed(\d+) : PLift \(Checked (\d+) (\d+) q(\d+)\)",group,re.M):
        i,n,b,qi = map(int,(i,n,b,qi))
        assert i == qi and n == offset+i*width and totals[i] == (n,b)
        assert q[qi][-1][0] == width and totals[i+1] == (n+width,q[qi][-1][1])
        for d,val in q[qi]:
            fc(n+d,val,cut,"multi-query prefix")
        found.add(i)
    assert found == set(range(expected_n))
    for i,(n,b) in totals.items():fc(n,b,cut,"named physical boundary")

for it,n,base,d,count in re.findall(r"^private noncomputable def early(\d+) : PLift \(W854\.SingleRank18.Checked (\d+) (\d+) \[\((\d+),(\d+)\)\]\)",suffix,re.M):
    fc(int(n),int(base),15430,"early block origin")
    fc(int(n)+int(d),int(count),15430,"early query")
ranks=[tuple(map(int,x)) for x in re.findall(r"^theorem rank(\d+) : Nat.primeCounting' (\d+) = (\d+) :=",suffix,re.M)]
assert [it for it,_,_ in ranks] == list(range(1,232)) and records["early query"] == 20
values=list(map(int,re.search(r"def values19 : List ℕ := \[([^]]+)\]",suffix)[1].split(',')))
arg_pairs=[tuple(map(int,v)) for v in re.findall(r"\((\d+),(\d+)\)",re.search(r"def ranks19 : List \(ℕ × ℕ\) := \[([^]]+)\]",suffix)[1])]
assert len(values) == len(ranks) == len(arg_pairs)
a = 1
for ((it,n,r),want,pair) in zip(ranks,values,arg_pairs):
    assert pair == (n,r) and n == 19*(a+1322164)-20868473
    rank_expect(n-1,r,"strict rank")
    b=max(a,min(1748116320732,r+1)); assert b == want and b > a
    a=b
assert a == 30841311
starttime=time.monotonic()
tops=sorted(checks)
end=tops[-1]; small=math.isqrt(2*end)+1
marks=bytearray([1])*(small+1);marks[:2]=b'\0\0'
for d in range(2,math.isqrt(small)+1):
    if marks[d]:marks[d*d::d]=bytes((small-d*d)//d+1)
primes=[i for i in range(3,small+1,2) if marks[i]]
assert 1+sum(i<15430 for i in primes)==1802 and 1+sum(i<24299 for i in primes)==2700
count=1;idx=0;next_start=0
for low in range(0,end,width):
    n=min(width,end-low); seg=bytearray([1])*n
    if low==0:seg[0]=0
    for prime in primes:
        first=(prime*prime-1)//2
        if first>=low+n:break
        k=max(first,low+((first-low)%prime))-low
        if k<n:seg[k::prime]=bytes((n-1-k)//prime+1)
    while idx<len(tops) and tops[idx]<=low+n:
        t=tops[idx]
        exact = count+seg.count(1,0,t-low)
        for v,kind in checks[t]:
            if exact!=v:raise ValueError((t,v,exact,kind))
        idx+=1
    count+=seg.count(1)
assert idx==len(tops)
report={'when':datetime.datetime.now(datetime.timezone.utc).isoformat(),'validated_lean_source_sha256':scope['source_sha256'],'validated_source_blob':scope['source_blob'],'source_bytes':len(physical),'all_queried_odd_positions':end,'distinct_checked_ends':len(tops),'inspected_assertions':records,'total_assertions':sum(records.values()),'sieve_bit_method':'Independent segmented byte flags, marking every odd multiple at or above the square of its prime. Starting count includes 2.','arithmetic_seconds':round(time.monotonic()-starttime,4),'last_absolute_prime_count':count,'last_trajectory_value':a,'status':'NUMERICAL_AND_SOURCE_SHAPE_VERIFIED'}
(p/'independent-mixed-sieve.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
