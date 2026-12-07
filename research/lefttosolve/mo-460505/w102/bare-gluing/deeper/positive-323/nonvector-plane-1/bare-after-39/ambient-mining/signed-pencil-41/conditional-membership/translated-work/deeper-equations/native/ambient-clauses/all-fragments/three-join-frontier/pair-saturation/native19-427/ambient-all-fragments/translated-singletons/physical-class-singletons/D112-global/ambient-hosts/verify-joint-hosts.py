"""Independent signed-pencil replay of simultaneous compulsory-host tests.

Usage: python verify-joint-hosts.py prior.bin root.txt forced-host.txt projection.json
Every local short set is an ordinary frozenset of physical direction integers.
The native closure is computed independently of the C++ enumeration and assigned
plane indices. Claimed additional long rejections are checked on all 121 carriers.
"""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys

maskfile,rootfile,forcedfile,projection=map(Path,sys.argv[1:])
prior=maskfile.read_bytes()
D=dict(tuple(map(int,l.split())) for l in rootfile.read_text().splitlines())
H=dict(tuple(map(int,l.split())) for l in forcedfile.read_text().splitlines())
receipt=json.loads(projection.read_text())
assert hashlib.sha256(prior).hexdigest()==receipt['input_signed_sha256']
N=2187
chunks=[[sum((x//p+y//p)%3*p for p in (1,3,9,27)) for y in range(81)] for x in range(81)]
def plus(x,y):return chunks[x%81][y%81]+81*chunks[x//81][y//81]
neg=[plus(x,x) for x in range(N)]
rep=[min(x,neg[x]) for x in range(N)]
def triple(d,s):return {d,rep[plus(d,s)],rep[plus(d,neg[s])]}
def permits(a,s):
    k=a*N+s
    return D.get(a,s)==s and not (prior[k>>3]>>(k%8)&1)
def line(a,b):return frozenset((a,b,rep[plus(a,b)],rep[plus(a,neg[b])]))
local=[i for i in range(1,27) if rep[i]==i]
lines={line(a,b) for a,b in combinations(local,2)}
parts=[(L,h,L-{h}) for L in lines for h in L]
a0=next(p for p in parts if p[0]==line(1,3) and p[1]==3)
def pack(p):return (local.index(p[1]),tuple(local.index(i) for i in p[2]))
patterns=[]
allpatterns=[]
for t in combinations(parts,3):
    used=frozenset.union(*(p[2] for p in t))
    if len(used)!=9:continue
    if any(all(p[0]==L or not p[2]&L for p in t) for L in lines):continue
    quad=tuple(local.index(i) for i in local if i not in used)
    allpatterns.append((quad,tuple(pack(p) for p in t)))
    if a0 in t:patterns.append((quad,tuple(pack(p) for p in t if p!=a0)))
assert len(patterns)==27 and len(allpatterns)==468
qcache={}
def quotient(E):
    Q=frozenset(E)
    if Q not in qcache:
        seen=set(Q);reps=[]
        for v in range(1,N):
            if v in seen:continue
            reps.append(v)
            for q in E:
                seen.update([plus(v,q),plus(neg[v],q)])
        assert len(reps)==121 and len(seen)==2187
        qcache[Q]=reps
    return qcache[Q]
def evaluate(dirs,pats):
    shared=[i for i in dirs if i in H]
    if len(shared)!=13 and (len(shared)>1 or any(H[i] for i in shared)):return set()
    pos=[permits(x,0) for x in dirs]
    opts={}
    def opt(p):
        if p not in opts:
            h,arms=p;s=dirs[h]
            opts[p]=any(all(permits(dirs[k],v) for k in arms) for v in [s,neg[s]])
        return opts[p]
    return {frozenset(dirs[k] for k in quad) for quad,supp in pats
            if all(pos[k] for k in quad) and all(opt(p) for p in supp)}
def plane_rows(d,s,short_trial=False):
    if not short_trial:assert all(permits(i,s) for i in triple(d,s))
    Q=[plus(x,y) for y in [0,s,neg[s]] for x in [0,d,neg[d]]]
    assert len(set(Q))==9
    for v in quotient(Q):
        V=(0,v,neg[v])
        dirs=[rep[plus(Q[i%9],V[i//9])] for i in local]
        yield dirs
def possible(h):
    d,s=divmod(h,N)
    if s:
        for dirs in plane_rows(d,s):
            Q=evaluate(dirs,patterns)
            if Q:yield frozenset(dirs),Q
        return
    # All [6 choose 2]_3 planes of the dimension-six vector quotient by d.
    assert permits(d,0)
    pats=[p for p in allpatterns if local.index(1) in p[0]]
    outside=set(range(1,N));outside.discard(d);outside.discard(neg[d]);seen=set()
    while outside:
        x=outside.pop()
        row=line(d,rep[x])
        for j in row:
            outside.discard(j);outside.discard(neg[j])
        for dirs in plane_rows(d,x,True):
            K=frozenset(dirs)
            if K in seen:continue
            seen.add(K);Q=evaluate(dirs,pats)
            if Q:yield K,Q
    assert len(seen)==11011

groups=sorted({min(triple(d,s))*N+s for d,s in D.items() if s})
catalog={};bygroup={}
for h in groups:
    bygroup[h]=set()
    for P,S in possible(h):
        assert catalog.setdefault(P,S)==S
        bygroup[h].add(P)
    assert bygroup[h]
def requirements(P,domains,maybe):
    result=[]
    for g,options in domains.items():
        if P in options:continue
        allowed=set()
        for q in options:
            contact=P&q
            if not contact:break
            if len(contact)==1:allowed.update(contact&maybe[q])
        else:
            if not allowed:return None
            result.append(allowed)
    return result
stages=[]
while True:
    active={g:{P for P in xs if catalog[P]} for g,xs in bygroup.items()}
    assert all(active.values())
    anyshort={P:frozenset.union(*S) for P,S in catalog.items() if S}
    new={}
    for P,S in catalog.items():
        if not S:new[P]=set();continue
        clauses=requirements(P,active,anyshort)
        new[P]=set() if clauses is None else {q for q in S if all(q&c for c in clauses)}
    gone=sum(len(catalog[P])-len(s) for P,s in new.items())
    stages.append([sum(bool(S) for S in new.values()),sum(map(len,new.values())),gone])
    catalog=new
    if not gone:break
rows=[]
for h in receipt['canonical_keys']:
    tested=0
    for P,S in possible(h):
        tested+=1
        clauses=requirements(P,active,anyshort)
        if clauses is not None and any(all(q&c for c in clauses) for q in S):
            raise ValueError(f'joint host exists for {h} on {sorted(P)}')
    rows.append([h,tested])
out=dict(condition='D112=1637',signed_input_sha256=receipt['input_signed_sha256'],
         signed_output_sha256=receipt['bitmask_sha256'],required_long_groups=len(groups),
         initial_native_planes=len(catalog),stages=stages,
         group_domains=[[h,len(bygroup[h]),len(active[h])] for h in groups],
         independently_replayed_new_families=len(rows),
         carriers_per_long=121,carriers_per_short=11011,
         possible_before_joint=sum(n for _,n in rows),replayed=rows)
print(json.dumps(out,separators=(',',':')))
