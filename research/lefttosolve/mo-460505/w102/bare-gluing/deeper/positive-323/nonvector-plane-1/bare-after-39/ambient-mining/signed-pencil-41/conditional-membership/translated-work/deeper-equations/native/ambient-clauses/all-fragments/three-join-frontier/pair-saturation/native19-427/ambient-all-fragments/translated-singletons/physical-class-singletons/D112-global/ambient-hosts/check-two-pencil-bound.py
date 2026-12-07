"""Validate the geometric pencil bounds for every surviving off-support plane.
The pair argument uses only intersections of vector spaces and native domain sizes.
"""
import array
import hashlib
import itertools
import json
from pathlib import Path
import sys

binfile,roots,forced=map(Path,sys.argv[1:])
fixed=dict(tuple(map(int,l.split())) for l in roots.read_text().splitlines())
H=frozenset(int(l.split()[0]) for l in forced.read_text().splitlines())
N=2187
def add(x,y):return sum((x//w+y//w)%3*w for w in (1,3,9,27,81,243,729))
ne=[add(i,i) for i in range(N)];rep=[min(i,ne[i]) for i in range(N)]
axes=[i for i in range(1,N) if i==rep[i]];pos={x:i for i,x in enumerate(axes)}
def bits(P):return sum(1<<pos[x] for x in P)
families={}
for d,s in fixed.items():
    if not s:continue
    A={d,rep[add(d,s)],rep[add(d,ne[s])]}
    families[min(A)*N+s]=bits(A|{rep[s]})
raw=binfile.read_bytes();v=array.array('H');v.frombytes(raw)
if sys.byteorder!='little':v.byteswap()
P0=bits(H);domains={k:[] for k in families}
norm=set(axes)
obligatory=0
for U in families.values():obligatory|=U
invisible=0
for j in range(0,len(v),13):
    p=sum(1<<i for i in v[j:j+13])
    native=[]
    for k,U in families.items():
        if p&U:
            assert p&U==U,'possible plane meets a required support only partially'
            domains[k].append(p);native.append(k)
    if not native:invisible+=1
    elif len(native)>1:assert p==P0
ordinary=[k for k,ds in domains.items() if ds!=[P0]]
assert len(ordinary)==35
for g,h in itertools.combinations(ordinary,2):
    assert not families[g]&families[h]
    assert not any(q&families[h] for q in domains[g])
    assert not any(q&families[g] for q in domains[h])
sizes=sorted(len(domains[k]) for k in ordinary)
assert sizes[0]>=14 and sizes[1]>=23
# Directly count all intersecting choices of one pencil for a choice of another.
max_forbidden=0
for g,h in itertools.permutations(ordinary,2):
    for p in domains[g]:
        n=sum(bool(p&q) for q in domains[h])
        assert n<=9
        max_forbidden=max(max_forbidden,n)
print(json.dumps(dict(scope='D112=1637, full 37-group necessary host compatibility',
    domain_sha256=hashlib.sha256(raw).hexdigest(),off_support_planes=invisible,
    root_group_sizes=sorted((k,len(ds)) for k,ds in domains.items()),
    unforced_pencils=35,smallest_domain=sizes[0],second_smallest_domain=sizes[1],
    abstract_max_host_intersections_with_trial=13,abstract_max_with_other_native=9,
    observed_max_with_other_native=max_forbidden,covered_ordinary_pairs=35*34//2,
    every_off_support_plane_has_pairwise_disjoint_witnesses=True),separators=(',',':')))
