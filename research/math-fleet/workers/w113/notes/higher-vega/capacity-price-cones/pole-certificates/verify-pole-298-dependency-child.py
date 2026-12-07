"""Replay one genuine exposed child using the immutable, independently verified preceding children."""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import gzip
import json
import sys
import numpy as np

source, certs, argument = sys.argv[1:]
source,certs=Path(source),Path(certs)
load=lambda p:json.loads(p.read_bytes())
f=int(argument)
original=(source/'original.json').read_bytes()
assert sha256(original).hexdigest()=='0b270aeaf50917b57c0abcda6bff165e8bcc8da8692fda26fd9f82b14db4ef7c'
g=json.loads(original);V=np.array(g['V'],dtype=np.int64);W=V.sum(axis=1)
A=np.array([[m>>j&1 for j in range(16)]for m in g['G']],dtype=np.int64)
forms=np.concatenate((np.eye(16,dtype=np.int64),np.array(g['rows'],dtype=np.int64)))
zero=[frozenset(map(int,np.flatnonzero(V@h==0)))for h in forms]
plan_path=certs/f'pole-298-{f}-physical.json.gz'
eq_path=certs/f'pole-298-{f}-equality.json.gz'
plan=json.loads(gzip.decompress(plan_path.read_bytes()))
eq=json.loads(gzip.decompress(eq_path.read_bytes()))
assert eq['physical']==plan_path.name and eq['sha256']==sha256(plan_path.read_bytes()).hexdigest()
assert plan['region']==298 and plan['inner_facet']==f and plan['outer_facet']==8 and plan['root_apices']==[541,11476]
assert plan['parent_certificate_sha256']==sha256((certs/'pole-298-inner-faces.json').read_bytes()).hexdigest()
previous_path=certs/'pole-298-eleven-children-equality-replay.json'
assert sha256(previous_path.read_bytes()).hexdigest()=='76295d428b8b0200bd0963f5a12b82369d605d221be9186bcbeb887edce93baa'
previous=load(previous_path)
proven={r['facet'] for r in previous['regions'] if r['complete_balanced_pentagons']}
roots=[frozenset(q)for q in previous['maximal_parent_cliques']]
core=zero[8] & zero[f]; ap=frozenset(plan['root_apices']); actual=core|ap
parent=(zero[8]|{541})-{11466,11468,11469,11471,11473,11474}
def physical(ids,z):
    z=np.array(z,dtype=np.int64)
    assert z.shape==(len(ids),16) and np.all(z>=0) and np.all(z<=2*V[ids]) and np.array_equal(z.sum(1),W[ids])
    return z
B={}
for i,opts in plan['controls'].items():
    a=int(i);assert a in actual
    B[a]=physical([a]*len(opts),opts)
def cliques(vertices,adj):
    def walk(z,p,e):
        if not p and not e:
            if z:yield frozenset(z)
            return
        pivot=max(p|e,key=lambda k:len(p&adj[k]))
        for k in list(p-adj[pivot]):
            yield from walk(z|{k},p&adj[k],e&adj[k]);p.remove(k);e.add(k)
    yield from walk(set(),set(vertices),set())
sets=set(roots);seen=set();entries=0;policies=0;cuts=0;inherited=0
@lru_cache(None)
def facets(b):
    parts={b&h for h in zero}-{b}
    return {v for v in parts if not any(v<u for u in parts)}
def walk(b,anchors,node):
    global entries,policies,cuts,inherited
    tag=node[0]
    if tag=='k':
        if len(node)==1:assert b|anchors<=parent
        else:
            dep=node[1];assert dep in proven and b|anchors<=((zero[8]&zero[dep])|ap)
        inherited+=1;return
    if tag!='p':
        assert tag in b;opposing={fac for fac in facets(b)if tag not in fac};got=set()
        for j,ch in node[1]:
            c=b&zero[j];assert c not in got and c in opposing;got.add(c);walk(c,anchors|{tag},ch)
        assert got==opposing;cuts+=1;return
    j=node[1];assert 0<=j<len(plan['leaves'])and j not in seen;seen.add(j)
    ids=sorted(b|anchors);M=W[ids];Q=np.zeros((len(ids),len(ids)),dtype=np.int64);den=0
    for m,s in plan['leaves'][j]:
        assert type(m)is int and m>0 and len(s)==len(ids) and all(type(k)is int and 0<=k<len(B[i])for i,k in zip(ids,s))
        zs=np.stack([B[i][k]for i,k in zip(ids,s)]);den+=m
        assert 29*den*int(max(M))**2<2**62
        Q+=m*(4*np.outer(M,M)-25*zs@A@zs.T);policies+=1
    assert den>0 and Q.min()>=0;entries+=len(ids)*(len(ids)+1)//2
    zz=np.flatnonzero(np.diag(Q)==0);adj={ids[i]:set(ids[t]for t in zz if i!=t and Q[i,t]==0)for i in zz}
    sets.update(cliques(adj,adj))
walk(core,ap,plan['tree'])
assert seen==set(range(len(plan['leaves'])))
def balanced(C):
    mask=np.any(V[sorted(C)]>0,axis=0);h=A[np.ix_(mask,mask)]
    classes={}
    for j,row in enumerate(h):classes.setdefault(tuple(row),[]).append(j)
    if len(classes)!=5:return False
    c=list(classes.values());h0=h[np.ix_([cc[0]for cc in c],[cc[0]for cc in c])]
    if not np.all(h0.sum(1)==2)or np.any(np.diag(h0)):return False
    for i,x in enumerate(c):
        for j,y in enumerate(c):
            if not np.all(h[np.ix_(x,y)]==h0[i,j]):return False
    local=V[sorted(C)][:,mask]
    return all(np.all(5*local[:,x].sum(1)==local.sum(1))for x in c)
controls={frozenset(r['ids']):r for r in eq['positive_controls']};used=set()
@lru_cache(None)
def close(c):
    if not c or any(c<=r for r in roots)or balanced(c):return
    r=controls[c];used.add(c);ids=r['ids'];assert len(c)==len(ids);z=physical(ids,r['selector']);res=4*np.outer(W[ids],W[ids])-25*z@A@z.T;assert res.min()>=0
    if 'positive_vertices'in r:
        zt=set(r['positive_vertices']);assert zt and zt<=c and all(res[ids.index(i),ids.index(i)]>0 for i in zt);close(c-zt)
    else:
        i,j=r['positive_pair'];assert i!=j and res[ids.index(i),ids.index(j)]>0;close(c-{i});close(c-{j})
maximal=[c for c in sets if not any(c<d for d in sets)]
for c in maximal:close(c)
assert used==set(controls)
print(json.dumps(dict(facet=f,original_generators=len(actual),physical_sha256=eq['sha256'],
                      equality_sha256=sha256(eq_path.read_bytes()).hexdigest(),previous_receipt=previous_path.name,
                      previous_receipt_sha256=sha256(previous_path.read_bytes()).hexdigest(),facets_verified=cuts,
                      inherited=inherited,physical_regions=len(seen),physical_policies=policies,
                      exact_integer_positions=entries,maximal_equality_candidates=len(maximal),
                      verified_equality_controls=len(used),all_terminal_supports_complete_balanced_pentagons=True),indent=2))
