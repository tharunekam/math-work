"""Capped training/holdout pilot for a witness-template cover; no universal enumeration."""
from collections import Counter
from functools import cache
from itertools import chain
from math import factorial
from pathlib import Path
from random import Random
from statistics import median
import json
import carry_probe as solver

TRAIN, TEST = 512, 1024
solver.NODE_LIMIT = 400_000
rng = Random(29257017)
def sample(k):
    res=[]
    while len(res)<k:
        ds=rng.sample('0123456789',10)
        if ds[0]!='0': res.append(int(''.join(ds)))
    return res

@cache
def path_count(counts, carry, want):
    if not any(counts):return int(carry==want)
    ways=0
    for target in (0,1):
        i=2*carry+target
        if not counts[i]:continue
        rest=list(counts);rest[i]-=1
        ways+=counts[i]*path_count(tuple(rest),target,want)
    return ways

def template(n,m):
    data=[None]*10;carry=0;cin=0;cout=0;allowed=0
    for a,b in zip(solver.decimal_digits(n),solver.decimal_digits(m)):
        co,z=divmod(a+b+carry,10)
        data[a]=(b,carry,co,z)
        cin|=carry<<a; cout|=co<<a
        carry=co
    types=Counter((i,o) for b,i,o,z in data)
    size=0
    for a,(b,i,o,z) in enumerate(data):
        if a==0 or b==0 or o!=carry or (o==0 and z==0):continue
        allowed|=1<<a
        remaining=tuple(types[c,t]-int((c,t)==(i,o)) for c in (0,1) for t in (0,1))
        size+=path_count(remaining,0,i)
    partner=[row[0] for row in data]
    rank=sum(sum(d<b for d in partner[j+1:])*factorial(9-j) for j,b in enumerate(partner))
    return rank*1024+cin,cin,cout,carry,allowed,size

class Cover:
    def __init__(self):
        self.rows=[]
        self.whole=0;self.cin=[0]*10; self.cout=[0]*10
        self.last=[[0]*10 for _ in range(2)]

    def add(self, t):
        point=1<<len(self.rows);self.rows.append(t);self.whole|=point
        packed,ci,co,f,allowed,coverage=t
        for a in range(10):
            if (ci>>a)&1:self.cin[a]|=point
            if (co>>a)&1:self.cout[a]|=point
            if (allowed>>a)&1:self.last[f][a]|=point

    def accepts(self,n):
        s0=self.whole;s1=0
        for a in solver.decimal_digits(n):
            compatible=(s0&~self.cin[a])|(s1&self.cin[a])
            s0=compatible&~self.cout[a];s1=compatible&self.cout[a]
            if not compatible:return False
        return bool((s0&self.last[0][a])|(s1&self.last[1][a]))

train=sample(TRAIN);test=sample(TEST);cap=Cover();batches=[]
for j,n in enumerate(train,1):
    if not cap.accepts(n):
        extra=list(solver.all_masks[len(solver.simple_masks):]);rng.shuffle(extra)
        options=[]
        for c in chain(solver.simple_masks,extra):
            m=solver.template(n,c)
            if m is None:continue
            options.append(template(n,m))
            if len(options)==8:break
        if not options:raise ValueError(n)
        cap.add(max(options,key=lambda t:t[-1]))
        assert cap.accepts(n)
    if j in (32,64,128,256,512):
        batches.append({'training_inputs':j,'templates':len(cap.rows),'fresh_test_hits':sum(map(cap.accepts,test))})
assert all(map(cap.accepts,train))
sizes=[t[-1] for t in cap.rows]
result={'training_inputs':TRAIN,'heldout_inputs':TEST,'dfs_nodes':solver.nodes,'training_covered':len(train),'stages':batches,
        'individual_coverage':{'min':min(sizes),'median':median(sizes),'max':max(sizes)},
        'packed_decimal_list_bytes_without_whitespace':len('['+','.join(str(t[0]) for t in cap.rows)+']')}
out=Path(__file__).resolve().parent
(out/'cover-templates.json').write_text(json.dumps([t[0] for t in cap.rows]))
print(json.dumps(result,indent=1))
