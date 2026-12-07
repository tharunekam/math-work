import itertools, json
from pathlib import Path
from collections import Counter
H=range(4);V=list(itertools.combinations(H,2));N=len(V)
I={p:i for i,p in enumerate(V)}
op=[next(j for j,vv in enumerate(V) if not set(v)&set(vv)) for v in V]
pairs=[(i,j) for i,j in enumerate(op) if i<j]; pi={i:k for k,ab in enumerate(pairs) for i in ab}
G=[[I[tuple(sorted((p[a],p[b])))] for a,b in V] for p in itertools.permutations(H)]
def canonical(E,S):
    return min(tuple((E[pi[g[j]]],S[g[j]]) for j in range(6)) for g in G)
orbits=Counter()
for e in itertools.product(range(3),repeat=3):
    for s in itertools.product(*(range(3-int(bool(e[pi[i]]))) for i in range(6))):
        if sum(s)+e.count(1)==9:orbits[canonical(e,s)]+=1
data=[]
for idx,(shape,size) in enumerate(sorted(orbits.items())):
    blocks=[list(v) for v in V];light=4;other=13
    for i,j in pairs:
        c=shape[i][0]
        if c==0:continue
        if c==1:x=light;light+=1
        else:x=other;other+=1
        blocks[i].append(x);blocks[j].append(x)
    for i,(t,s) in enumerate(shape):
        for j in range(s):blocks[i].append(light);light+=1
        while len(blocks[i])<4:blocks[i].append(other);other+=1
    assert light==13
    C=sum(bool(shape[i][0]) for i,j in pairs)
    assert other==16-C and all(len(b)==len(set(b))==4 for b in blocks)
    data.append(dict(id=idx,size=size,shape=shape,blocks=blocks,ncore=other,opposite_shared=C))
print(len(orbits),sum(orbits.values()),Counter(x["opposite_shared"] for x in data))
Path("templates-284.json").write_text(json.dumps(data)+"\n")
with open("templates-284.txt","w") as file:
    for x in data:
        print(x['id'],x['ncore'],x['opposite_shared'],file=file)
        for row in x['blocks']:print(*row,file=file)
