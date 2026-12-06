"""List every sparse graph through six edges on ten vertices using its connected components."""
import itertools
from pathlib import Path
from functools import lru_cache
import json
import sys
def main(out,small):
    def canonical(n,e):
        deg=[0]*n
        for a,b in e:deg[a]+=1;deg[b]+=1
        groups=[list(itertools.permutations([i for i,v in enumerate(deg) if v==k])) for k in sorted(set(deg))]
        best=None
        for blocks in itertools.product(*groups):
            order=sum(blocks,()); inv={v:i for i,v in enumerate(order)}
            code=tuple(sorted(tuple(sorted((inv[a],inv[b]))) for a,b in e))
            if best is None or code<best:best=code
        return best
    current={(2,((0,1),))};comp=[]
    for size in range(1,7):
        comp.extend((size,n,e) for n,e in current)
        if size==6:break
        nexts=set()
        for n,e in current:
            for a in range(n):
                for b in range(a+1,n+1):
                    if (a,b) in e:continue
                    v=max(n,b+1);nexts.add((v,canonical(v,e+((a,b),))))
        current=nexts
    comp.sort()
    result=[]
    def rec(lo,used,sites,edges):
        if used:result.append((used,tuple(edges)))
        for j in range(lo,len(comp)):
            m,n,e=comp[j]
            if used+m>6 or sites+n>10:continue
            rec(j,used+m,sites+n,edges+[(a+sites,b+sites) for a,b in e])
    rec(0,0,0,[])
    graph=sorted(result);assert len(graph)==len(set(graph))
    for n in range(1,7):print(n,sum(x==n for x,_ in graph),flush=True)
    (out/'ten-marked-atlas.tsv').write_text(''.join(str(n)+' '+' '.join(str(10*a+b) for a,b in e)+'\n' for n,e in graph))
    obs=[t['pattern'] for line in small.read_text().splitlines() if (t:=json.loads(line))['n']==5 and max(t['pattern'])<5]
    (out/'five-site-small-bans.tsv').write_text(''.join(''.join(map(str,w))+'\n' for w in obs))
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
