from collections import Counter
from itertools import combinations,product
edges=[(x,i) for i in range(3) for x in range(8) if x & (1<<i)==0]
faces=[sum(1<<edges.index(e) for e in [(x,i),(x^(1<<j),i),(x,j),(x^(1<<i),j)]) for i,j in combinations(range(3),2) for x in range(8) if x&((1<<i)|(1<<j))==0]
catalog={s:[h for h in range(4096) if h.bit_count()==s and all(f&h!=f for f in faces)] for s in (8,9)}
rowedges=[(0,1),(2,3),(0,2),(1,3)]
def run(tup,budget):
    cross=[(v,v^(1<<j),sum(1<<l for l,(a,b) in enumerate(rowedges) if (tup[a]&tup[b])>>k&1)) for k,(v,j) in enumerate(edges) if v]
    strong=[(x,y,m.bit_count()) for x,y,m in cross if m.bit_count()>2]
    if any(w>=3+budget for x,y,w in strong): return False
    weakspots=set(range(1,8)) if budget else {0}
    for x,y,w in strong:weakspots.intersection_update((x,y))
    if not weakspots:return False
    for spot in weakspots:
        seq=sorted(range(1,8),key=lambda z:(z!=spot,-sum(m.bit_count() for x,y,m in cross if z in (x,y))))
        mask=[0]*8
        def dfs(step):
            if step==len(seq):return True
            z=seq[step]
            need=0
            for x,y,c in cross:
                if z==x and mask[y]:need |=c &~mask[y]
                if z==y and mask[x]:need |=c &~mask[x]
            for miss in range(1,16):
                if miss.bit_count()!=(2 if spot==z else 1) or miss&need!=need:continue
                mask[z]=miss
                if dfs(step+1):return True
            mask[z]=0
            return False
        if dfs(0):return True
    return False
if __name__=='__main__':
    for size,budget in ((9,1),(8,0)):
        eligible=0
        for q in product(catalog[size],catalog[9],catalog[9],catalog[9]):
            eligible += run(q,budget)
        print(size,eligible,flush=True)
