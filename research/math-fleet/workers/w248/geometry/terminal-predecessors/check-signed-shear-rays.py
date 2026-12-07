"""Build disjoint signed shear rays in eight genuine small principal quotients."""
from collections import deque
import json

def test(n):
    def marks(x):
        a,b,c,d = x
        return [(b,-a,d,-c),(-b,a,-d,c),(a,a+b,c,c+d),(a,b-a,c,d-c)]
    def reduce(x):
        return tuple(v % n for v in x)
    idmat=(1,0,0,1)
    dist={idmat:0}
    levels=[[idmat]]
    while levels[-1]:
        new=[]
        for x in levels[-1]:
            for y in map(reduce,marks(x)):
                if y not in dist:
                    dist[y]=dist[x]+1
                    new.append(y)
        levels.append(new)
    levels.pop()
    def step(x,e):
        a,b,c,d=x
        return (a,(b+e*a)%n,c,(d+e*c)%n)
    results=[]
    for r,layer in enumerate(levels[:-1]):
        for k in range(1,min(4,len(levels)-1-r)+1):
            options={}
            targets={}
            for x in layer:
                options[x]=[]
                for e in (1,-1):
                    y=x
                    for i in range(1,k+1):
                        y=step(y,e)
                        if dist[y]!=r+i:
                            break
                    else:
                        if all(u!=y for u,_ in options[x]):
                            options[x].append((y,e))
                            targets.setdefault(y,[]).append(x)
            # All bipartite components have maximum degree two.
            seen=set()
            deficit=0
            for start in layer:
                if start in seen:
                    continue
                queue=[start]
                seen.add(start)
                excess=0
                for v in queue:
                    if dist[v]==r:
                        excess+=1
                        adj=[y for y,_ in options[v]]
                    else:
                        excess-=1
                        adj=targets[v]
                    assert len(adj)<=2
                    for z in adj:
                        if z not in seen:
                            seen.add(z)
                            queue.append(z)
                assert abs(excess)<=1
                deficit+=max(excess,0)
            # Verify an independently constructed maximum family physically.
            match={}
            def augment(x,visited):
                for y,e in options[x]:
                    if y in visited:
                        continue
                    visited.add(y)
                    if y not in match or augment(match[y][0],visited):
                        match[y]=(x,e)
                        return True
                return False
            for x in layer:
                augment(x,set())
            assert len(match)==len(layer)-deficit
            occupied=set()
            for y,(x,e) in match.items():
                v=x
                for i in range(k+1):
                    assert v not in occupied and dist[v]==r+i
                    occupied.add(v)
                    if i<k:
                        v=step(v,e)
                assert v==y
            results.append([r,k,len(layer),len(levels[r+k]),len(match),deficit])
    return dict(n=n,order=len(dist),diameter=len(levels)-1,comparison=results)

if __name__=='__main__':
    print(json.dumps([test(n) for n in [7,11,17,25,29,37,49,53]],separators=(',',':')))
