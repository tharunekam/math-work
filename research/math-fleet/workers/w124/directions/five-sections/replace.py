"""Enumerate all conflict-free orbit replacements with the other anchors fixed."""
from construct import candidates,coverage,orbit
from itertools import combinations
from pathlib import Path
import argparse,json

def search(path,erased,out,limit):
    rows=[tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    domains=[[ (mask,r) for r in candidates(i//2,i%2,None,None) if (mask:=coverage(r))] for i in range(10)]
    slots=[coverage(r) for r in rows]
    tried=nodes=fixed=0
    for discard in combinations(range(10),erased):
        tried+=1
        used=0;remaining=set(discard)
        for i in range(10):
            if i in remaining:continue
            if used&slots[i]:break
            used|=slots[i]
        else:
            fixed+=1
            groups={i:[(m,r) for m,r in domains[i] if not m&used] for i in discard}
            def dfs(groups,now):
                nonlocal nodes
                if not groups:return now
                nodes+=1
                if nodes>limit:raise TimeoutError(str((erased,tried,fixed,nodes)))
                i=min(groups,key=lambda j:len(groups[j]))
                others={j:vals for j,vals in groups.items() if j!=i}
                for m,r in groups[i]:
                    rest={j:[x for x in vals if not m&x[0]] for j,vals in others.items()}
                    if all(rest.values()):
                        result=dfs(rest,{**now,i:r})
                        if result:return result
                return None
            new=dfs(groups,{})
            if new:
                bases=[new.get(i,r) for i,r in enumerate(rows)]
                for i,r in enumerate(bases):
                    assert all(not coverage(r)&coverage(q) for q in bases[:i])
                out.mkdir(exist_ok=True)
                (out/'bases.json').write_text(json.dumps(bases)+'\n')
                blocks=sorted(b for r in bases for b in orbit(r))
                (out/'directions.txt').write_text(''.join(' '.join(map(str,b))+'\n' for b in blocks))
                secs=[[sign*(1+13*g+x) for x in range(13)] for g in range(5) for sign in (1,-1)]
                (out/'sections.json').write_text(json.dumps(secs)+'\n')
                print(json.dumps(dict(found=True,erased=erased,retained=list(set(range(10))-remaining),
                                      fixed=fixed,tried=tried,nodes=nodes)));return
    print(json.dumps(dict(found=False,erased=erased,fixed=fixed,tried=tried,nodes=nodes)))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('size',type=int)
    p.add_argument('--nodes',type=int,default=1000000);p.add_argument('--out',type=Path,default=Path(__file__).parent/'model-ten')
    args=p.parse_args();search(args.source,args.size,args.out,args.nodes)
