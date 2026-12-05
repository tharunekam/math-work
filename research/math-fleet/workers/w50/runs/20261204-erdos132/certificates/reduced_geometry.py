"""Decode the canonical small patterns and return explicit embedded witness words."""
from itertools import combinations,permutations
from pathlib import Path
import json
from check_witnesses import read_models

class SmallPatterns:
    def __init__(self,folder):
        self.models=read_models(folder/'models.tsv')
        selected={entry['id'] for entry in json.loads((folder/'reduced-obstructions-256.json').read_text())}
        self.patterns={size:{} for size in (4,5,6,7)}
        self.pairs={size:list(combinations(range(size),2)) for size in self.patterns}
        for model in sorted(selected):
            size,kind,edge_list,g=self.models[model]
            assert kind=='F'
            table=self.patterns[size]
            for perm in permutations(range(size)):
                colors=tuple(g[perm[i]][perm[j]] for i,j in self.pairs[size]);key=self.normalize(colors)
                if key in table:
                    if table[key][0]!=model:raise ValueError('catalogue orbit overlap')
                else:table[key]=(model,perm,colors)
    @staticmethod
    def normalize(word):
        mapping={};return tuple(mapping.setdefault(c,len(mapping)) for c in word)
    def match(self,g,sub):
        size=len(sub);colors=tuple(g[sub[i]][sub[j]] for i,j in self.pairs[size]);item=self.patterns[size].get(self.normalize(colors))
        if item is None:return None
        model,perm,original=item;mapping=dict(zip(original,colors));unused=iter(sorted(set(range(4))-set(mapping.values())))
        for c in range(4):
            if c not in mapping:mapping[c]=next(unused)
        return model+sum(site<<(16+4*idx) for idx,site in zip(perm,sub))+sum(mapping[c]<<(52+2*c) for c in range(4))
    def refute(self,g,added):
        base=len(g)-added;last=tuple(range(base,len(g)))
        for size in self.patterns:
            for old in combinations(range(base),size-added):
                w=self.match(g,old+last)
                if w is not None:return w
        return None
    def ambient(self,m,rows,cross):
        n=self.models[m][0];g=[list(row)+[0]*len(rows) for row in self.models[m][3]]
        g += [[0]*(n+len(rows)) for _ in rows]
        for at,r in enumerate(rows,n):
            for i in range(n):g[i][at]=g[at][i]=r>>(2*i)&3
        for (a,b),c in zip(combinations(range(n,n+len(rows)),2),cross,strict=True):g[a][b]=g[b][a]=c
        return g
