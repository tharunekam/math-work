"""Independently regenerate depth-two constraints and evaluate registered chain/edge semantics."""
from collections import Counter, defaultdict
from hashlib import sha1,sha256
from itertools import combinations, product
from pathlib import Path
import json,sys

src=Path(sys.argv[1]); out=Path(sys.argv[2]); n=15; depth=2
root=Path(__file__).resolve().parent
parent=(root/'registered-parent.lean').read_bytes()
assert sha1(b'blob '+str(len(parent)).encode()+b'\0'+parent).hexdigest()=='d059dd3b395b1106ce8620566f0614a5247c4f27'
pairs=list(combinations(range(n),2)); triples=list(combinations(range(n),3)); quads=list(combinations(range(n),4))
ids={}
def register(*key):
    if key not in ids:ids[key]=len(ids)+1
def v(*key):return ids[key]
# Number symbols by their specified first occurrence, independently of the constraint construction below.
for t in triples:register('o',*t)
for a,b,c in triples:
    if b-a>=2:
        for k in 'uv':register(k,a,b,c)
for a,c in pairs:
    if c-a>=3:
        register('m',a,c)
        for d in range(c+1,n):register('z',a,c,d)
for b,c in pairs:
    if b>=2:register('r',depth,b,c)
    if b>=3:register('r',0,b,c)
for k in range(depth):
    for a in range(n):
        register('two',k,a);register('three',k,a)
        for b in range(a+1,n):
            register('r',k,a,b);register('r',k+1,a,b)
            for c in range(b+1,n):
                for i,p,q in [(k,b,c),(k+1,a,c),(k,a,c),(k+1,a,b),(k,a,b),(k+1,b,c)]:
                    register('r',i,p,q)
expected=Counter();categories=Counter()
def row(cat,*lits):
    expected[tuple(sorted(lits))]+=1;categories[cat]+=1
# Packet is exactly avoidance of 101 or 010 on each ordered subsequence of three entries.
def packet(word):
    a,b,c,d=word
    return a==b==c or (a==b and c==d) or b==c==d
for word in product([False,True],repeat=4):
    assert packet(word)==all(not(x==z!=y) for x,y,z in combinations(word,3))
for t in quads:
    a,b,c,d=t; o=[v('o',*x) for x in combinations(t,3)]
    for x,y,z in combinations(o,3):
        row('packet',-x,y,-z);row('packet',x,-y,z)
    for s,tag in [(1,'u'),(-1,'v')]:
        row('four witnesses',-s*o[0],-s*o[-1],v(tag,a,c,d))
for a,c,d in triples:
    if c-a<2:continue
    u,w=v('u',a,c,d),v('v',a,c,d)
    row('separate four/four',-u,v('m',a,d));row('separate four/four',-w,-v('m',a,d))
    row('packet shortcut',-u,v('o',a,c,d));row('packet shortcut',-w,-v('o',a,c,d))
    for e in range(d+1,n):
        row('no positive five',-u,-v('o',c,d,e))
        row('negative five witness',-w,v('o',c,d,e),v('z',a,d,e))
for a,d,e in triples:
    if d-a<3:continue
    z=v('z',a,d,e)
    for b in range(a+1,e):row('separate three/five',-z,-v('o',a,b,e))
    for f in range(e+1,n):row('no negative six',-z,v('o',d,e,f))
for t,s in zip(combinations((6,7,8,9),3),[1,1,-1,-1]):row('central',s*v('o',*t))
seeds=[]
for a,b,c in triples:
    if b-a>=2:row('terminal forbidden',-v('u',a,b,c),-v('r',depth,b,c))
    if b-a>=3:
        z=v('z',a,b,c);seeds.append(z);row('seed in first layer',-z,v('r',0,b,c))
row('seed exists',*seeds)
for k in range(depth):
    for a,b in pairs:
        row('carry',-v('r',k,a,b),v('r',k+1,a,b))
        row('length two source',-v('r',k,a,b),v('two',k,a))
    for a,b,c in triples:
        o=v('o',a,b,c)
        ascending=[(a,b),(a,c),(b,c)]
        for s,path in [(1,ascending[::-1]),(-1,ascending)]:
            for p,q in zip(path,path[1:]):row('signed directed edges',-s*o,-v('r',k,*p),v('r',k+1,*q))
        row('positive three source',-o,-v('r',k,b,c),v('three',k,a))
        row('negative three destination',-v('three',k,a),o,v('r',k+1,b,c))
        if b-a>=2:row('negative four destination',-v('two',k,a),-v('v',a,b,c),v('r',k+1,b,c))
raw=(src/'depth2.cnf').read_bytes();header,*lines=raw.decode().splitlines()
assert header=='p cnf 1925 27374' and len(ids)==1922
actual=Counter(tuple(sorted(map(int,line.split()[:-1]))) for line in lines)
assert all(line.endswith(' 0') for line in lines)
if expected!=actual:raise ValueError((list((expected-actual).items())[:4],list((actual-expected).items())[:4]))
# Test the actual H2 predicate against the independent SAT witness. Quantify over all Fin 15 pairs,
# including non-increasing pairs, exactly as in the registered type.
w=json.loads((src/'depth1-witness.json').read_bytes())
wbits=w['orientation_signs_in_lexicographic_triple_order'];assert len(wbits)==len(triples)
h=dict(zip(triples,map(int,wbits)));assert all(packet([h[x] for x in combinations(t,3)]) for t in quads)
assert [h[x] for x in combinations((6,7,8,9),3)]==[1,1,0,0]
C=defaultdict(set)
for k in range(2,7):
    for t in combinations(range(n),k):
        for s in [0,1]:
            if all(h[t[i:i+3]]==s for i in range(k-2)):C[s,k,t[0]].add(t[-2:])
seeds=set().union(*(C[0,5,a] for a in range(n)))
terminals=set().union(*(C[1,4,a] for a in range(n)))
assert seeds and all(not C[1,5,a] and not C[0,6,a] for a in range(n))
for a in range(n):
    for j,k in [(4,4),(3,5)]:
        assert {p[1] for p in C[1,j,a]}.isdisjoint(q[1] for q in C[0,k,a])
signed=set()
for a,b,c in triples:
    u,m,vv=(a,b),(a,c),(b,c)
    if h[a,b,c]:signed.update([(vv,m),(m,u)])
    else:signed.update([(u,m),(m,vv)])
allpairs=list(product(range(n),repeat=2))
edges={(p,q) for p,q in product(allpairs,repeat=2) if (p,q) in signed or any(
    (p in C[1,3,a] and q in C[0,3,a]) or (p in C[1,2,a] and q in C[0,4,a]) for a in range(n))}
visited=seeds.copy(); layers=[]; reachable=[]
for k in range(3):
    reachable.append(visited.copy())
    hits=sorted(visited&terminals);layers.append({'depth':k,'reachable_pairs':len(visited),'reachable_terminals':hits})
    visited|={q for p,q in edges if p in visited}
assert not layers[0]['reachable_terminals'] and not layers[1]['reachable_terminals'] and layers[2]['reachable_terminals']
# Interpret every one-way auxiliary exactly. On this witness, all rows except the forced
# depth-two terminal exclusions must hold. This also cross-checks variable meaning and polarity.
def semantic(key):
    tag,*xs=key
    if tag=='o':return bool(h[tuple(xs)])
    if tag in ('u','v','z'):
        a,b,c=xs
        return (b,c) in C[{'u':1,'v':0,'z':0}[tag],5 if tag=='z' else 4,a]
    if tag=='m':
        a,c=xs
        return any(q[1]==c for q in C[1,4,a])
    if tag=='r':
        k,b,c=xs
        return (b,c) in reachable[k]
    k,a=xs
    return bool(C[1,2 if tag=='two' else 3,a]&reachable[k])
truth={i:semantic(key) for key,i in ids.items()}
fail=Counter({c:m for c,m in actual.items() if not any(truth[abs(l)]==(l>0) for l in c)})
wanted=Counter(tuple(sorted((-v('u',a,b,c),-v('r',2,b,c)))) for a,b,c in triples
               if (b,c) in C[1,4,a] and (b,c) in reachable[2])
assert wanted and fail==wanted
example=[(3,14),(9,13),(11,12)]
assert example[0] in seeds and example[-1] in terminals and all(x in edges for x in zip(example,example[1:]))
assert example[0] in C[1,2,3] and example[1] in C[0,4,3]
assert example[1] in C[1,3,8] and example[2] in C[0,3,8]
result=dict(canonical_parent_blob='d059dd3b395b1106ce8620566f0614a5247c4f27',cnf_sha256=sha256(raw).hexdigest(),
    checked_clauses=sum(actual.values()),active_variables=len(ids),declared_variables=1925,clause_families=dict(categories),
    witness_orientation_sha256=sha256(wbits.encode()).hexdigest(),ordered_pair_domain=len(allpairs),
    directed_edges=len(edges),distinct_negative_five_seeds=len(seeds),distinct_positive_four_terminals=len(terminals),
    bfs=layers,shortest_distance=2,illustrative_path=example,
    semantic_countermodel_test={'satisfied_rows':sum(actual.values())-sum(fail.values()),'failed_terminal_exclusions':sum(fail.values())})
out.write_text(json.dumps(result,indent=2)+'\n')
print(result['cnf_sha256'],result['checked_clauses'],result['directed_edges'],result['bfs'])
