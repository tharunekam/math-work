"""Replay the capped extension calculation from one ten-site template."""
import json
from itertools import combinations,product
from collections import Counter
from pathlib import Path
root=Path(__file__).absolute().parent
src=root.parent/'finite/ten-site-five-distance-words.json'
models=json.loads(src.read_text())['models']
models=[(r['index'],list(map(int,r['word']))) for r in models]
def hist(xs): return tuple(xs.count(k) for k in range(5))
def edges(word):
    ps=[[None]*10 for _ in range(10)]
    for (i,j),c in zip(combinations(range(10),2),word): ps[i][j]=ps[j][i]=c
    return ps
def deck(h): return tuple(sorted(h))
hists={deck(hist(row)) for _,row in models}
capped_bases=[(n,hist(w)) for n,w in models if max(hist(w))<=13]
cases=[]; capped=[]; 
for n,w in models:
    b=hist(w)
    if max(b)>13:continue
    a=[hist(row) for row in edges(w)]
    tab=Counter()
    for H in product(*(range(z,14) for z in b)):
        if sum(H)!=55:continue
        tab['capped parent profiles']+=1
        opts=[]
        for row in a:
            opts.append([c for c in range(5) if deck([v-x-int(i==c) for i,(v,x) in enumerate(zip(H,row))]) in hists])
        if not all(opts):continue
        tab['nonempty options']+=1
        for star in product(*opts):
            tab['candidate stars']+=1
            if any(p+q!=s for p,q,s in zip(hist(star),b,H)):continue
            tab['compatible stars']+=1
            M=edges(w)
            for i in range(10):M[i].append(star[i])
            M.append(list(star)+[None])
            vs=[hist(row) for row in M]
            six=Counter(len(set(M[i][j] for i,j in combinations(core,2))) for core in combinations(range(11),6))
            cycle=[0]
            while len(cycle)<11:
                nxt=[i for i in range(11) if i not in cycle and M[i][cycle[-1]]==0]
                if not nxt:break
                cycle.append(nxt[0])
            offsets=[M[cycle[0]][cycle[j]] for j in range(1,6)] if len(cycle)==11 else []
            cyclic=bool(offsets) and all(M[cycle[i]][cycle[j]]==offsets[min(j-i,11-j+i)-1] for i,j in combinations(range(11),2))
            capped.append(dict(index=n,star=star,hist=H,vertices=vs,six_subsets=dict(six),cycle=cycle,offset_hues=offsets,cyclic=cyclic))
    cases.append((n,dict(tab)))
out=dict(capped_bases=capped_bases,cases=cases,capped=capped)
print(json.dumps(out))
