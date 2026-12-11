# Independent exact inventory, selected-class membership/ranking, full lift enumeration,
# and direct SymPy enumeration of all global minimizers.
from collections import Counter
from math import comb
from pathlib import Path
from hashlib import sha256
from sympy import isprime, primerange
import json
A,Z,M=1250000000000001,1279999999999999,7420738134810
seeds=[166783506456973,436077899932483,923076444540835]
q=list(primerange(2,38)); assert M==__import__('math').prod(q)
f=[(2,1),(3,2)]
while f[-1][1]+f[-2][1]<=Z:f.append((f[-1][0]+1,f[-1][1]+f[-2][1]))
c=[]
for t in range(1,100):
    v=comb(2*t,t)//(t+1)
    if v>Z:break
    c.append((t,v))
inv=Counter(x+y for _,x in f for _,y in c if x+y+3<=Z)
assert len(inv)==2076
raw=Path('primary-classes.tsv').read_bytes();assert raw==Path('audit-classes.tsv').read_bytes()
rank=[tuple(map(int,l.split())) for l in raw.decode().splitlines()];assert len(rank)==32768 and rank==sorted(set(rank))
classes=sorted(r for _,r in rank);assert len(set(classes))==len(classes)
# Precompute Python integer residue masks independently, use full intersection.
masks={p:[0]*p for p in q}
for i,x in enumerate(sorted(inv)):
    for p in q:masks[p][x%p]|=1<<i
full=(1<<len(inv))-1
for score,r in rank:
    assert r%2==1 and any(sum(r%p!=s%p for p in q)==3 for s in seeds)
    m=full
    for p in q:m&=full^masks[p][r%p]
    assert m.bit_count()==score
stats=[];total=Counter();mins=[];minimum=999;witnesses=triples=tests=targets=0;rawbytes=0
for i in range(8):
    primary=Path(f'primary-{i}.tsv').read_bytes();assert primary==Path(f'audit-{i}.tsv').read_bytes();rawbytes+=len(primary)
    selected=classes[len(classes)*i//8:len(classes)*(i+1)//8]
    expected=[n for r in selected for n in range(A+(r-A)%M,Z+1,M)]
    actual=[];hist=Counter();wi=tr=0
    for line in primary.splitlines():
        n,w,k,*ss=map(int,line.split());actual.append(n);assert len(ss)==len(set(ss))==w and ss==sorted(ss)
        assert all(s in inv and n-s>=3 and (n-s)%2 for s in ss)
        assert sum(inv[s] for s in ss)==k
        hist[k]+=1;wi+=w;tr+=k
        if k<minimum:minimum=k;mins=[]
        if k==minimum:mins.append((n,ss))
    assert actual==expected
    logs=[]
    for mode in ['primary','audit']:
        words=Path(f'{mode}-{i}.log').read_text().splitlines()[0].split();d=dict(w.split('=') for w in words)
        assert int(d['targets'])==len(expected) and int(d['witnesses'])==wi and int(d['triples'])==tr and int(d['min_indexed'])==min(hist)
        logs.append(int(d['tests']))
    assert logs[0]==logs[1]
    tests+=logs[0];targets+=len(expected);witnesses+=wi;triples+=tr;total.update(hist)
    stats.append(dict(shard=i,targets=len(expected),tests=logs[0],witnesses=wi,triples=tr,minimum=min(hist),sha256=sha256(primary).hexdigest(),bytes=len(primary)))
verified=[]
for n,ss in mins:
    w=[(s,t,n-x-y) for s,x in f for t,y in c if n-x-y>=3 and (n-x-y)%2 and isprime(n-x-y)]
    assert len(w)==minimum and sorted(set(n-p for _,_,p in w))==ss
    verified.append(dict(n=str(n),witnesses=[[s,t,str(p)] for s,t,p in w]))
result=dict(interval=[str(A),str(Z)],modulus=str(M),seeds=list(map(str,seeds)),ranked_raw=2035008,ranked_unique=2034968,selected_classes=len(rank),best_score=rank[0][0],cutoff_score=rank[-1][0],class_sha256=sha256(raw).hexdigest(),shifts=len(inv),targets=targets,tests_per_mode=tests,distinct_prime_witness_occurrences=witnesses,indexed_triples=triples,min_indexed=minimum,minimizers=verified,histogram=dict(sorted(total.items())),shards=stats,raw_bytes_per_mode=rawbytes,source_sha256=sha256(Path('search.cpp').read_bytes()).hexdigest(),audit_source_sha256=sha256(Path('audit.py').read_bytes()).hexdigest(),counterexamples=total[0])
Path('result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
