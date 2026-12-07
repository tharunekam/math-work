"""Close positive disjunctive implications and test complete primitive contradictions."""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import struct
from importlib.machinery import SourceFileLoader
g=SourceFileLoader('g','strip-native-holes.py').load_module();u=g.P;N=2187
edgefile=u.read('native-d57-positive-implications.json')
data=u.raw(edgefile,'full_shared_pairs_zlib_base64','full_shared_pairs_sha256');edges=defaultdict(set)
for a,b in struct.iter_unpack('<II',data):edges[a].add(b)
fixed=set(edgefile['fixed_common'])
initial=u.read('d57-both-physical-native-masks.json');mask=u.raw(initial,'bitmask_zlib_base64','bitmask_sha256')
allk=set(edges)|{q for vs in edges.values()for q in vs}|fixed
bads=set()
for z in g.get_rule_files():
    if len(z)>=2 and all(v in allk for v in z):bads.add(tuple(sorted(z)))
for z in u.read('stripped-34-native-bare.json')['clauses']:
    if all(c in allk for c in z):bads.add(tuple(sorted(z)))
anchors=defaultdict(list)
for z in bads:
    # Only nonfixed literals need to be searched per root.
    pending=frozenset(set(z)-fixed)
    assert pending
    anchors[min(pending)].append((pending,z))
@lru_cache(None)
def arms(k):return u.arms(k)
@lru_cache(None)
def opposite(a):return u.direction(a)
@lru_cache(None)
def sec(a,b):return (opposite(u.add(a,b)),opposite(u.add(a,b,-1)))
facts_by_axis={d:k for k in fixed for d in arms(k)}
fixedholes={opposite(k%N):k for k in fixed if k%N}
out=[]; maxn=0;hist=Counter();st=Counter()
for root,nexts in sorted(edges.items()):
    if root in fixed or mask[root//8]&(1<<(root%8)):continue
    parent={root:None};todo=[root]
    while todo:
        a=todo.pop()
        for b in sorted(edges[a] if a in edges else ()):
            if b not in fixed and b not in parent:
                parent[b]=a;todo.append(b)
    cols=parent.keys();maxn=max(maxn,len(cols))
    reason=None; ax=facts_by_axis.copy();holes=fixedholes.copy();shorts={k//N for k in fixed if not k%N}
    for k in sorted(cols):
        if mask[k//8]&(1<<(k%8)):reason=['existing negative',[k]];break
        for d in arms(k):
            if d in ax and ax[d]!=k:reason=['two distinct sums on an axis',[k,ax[d]]];break
            ax[d]=k
        if reason:break
        if k%N:
            h=opposite(k%N)
            if h in holes and holes[h]!=k:reason=['common nonshort hole for distinct long families',[k,holes[h]]];break
            holes[h]=k
        else:shorts.add(k//N)
    if not reason:
        for d in shorts:
            if d in holes:
                reason=['short point is a long orbit hole',[d*N,holes[d]]];break
    if not reason:
        for a,b in combinations(sorted(shorts),2):
            for c in sec(a,b):
                if c in shorts:reason=['collinear short triple',[a*N,b*N,c*N]];break
            if reason:break
    if not reason:
        for x in sorted(cols):
            for pending,z in anchors[x]:
                if pending<=cols:reason=['physically certified signed clause',list(z)];break
            if reason:break
    if reason:
        chains={}
        for d in reason[1]:
            if d in fixed:chains[d]='fixed';continue
            p=d;steps=[]
            while p is not None:steps.append(p);p=parent[p]
            chains[d]=steps[::-1]
        out.append([root,reason,chains]);hist[reason[0]]+=1
    st[len(parent)]+=1
new=sorted({r[0]for r in out});buf=bytearray(mask)
for k in new:
    for a in arms(k):
        v=a*N+k%N;assert not buf[v//8]&(1<<(v%8));buf[v//8]|=1<<(v%8)
u.save('d57-positive-implication-refutations.json',dict(condition='Bare specimen 323 conditioned on D1297=57',prior=u.sha(mask),source_positive_pairs=u.sha(data),tested=sum(st.values()),propagated_sizes=st,largest_reachable_set=maxn,relevant_primitive_nogoods=len(bads),refutations=out,rules_by_reason=hist,additional_families=new,signed_cells=u.pop(buf),bitmask_sha256=u.sha(buf),bitmask_zlib_base64=u.pack(buf)))
print('new from positive closure',len(new),hist,'largest',maxn,'conditional signed',u.pop(buf),u.sha(buf))
