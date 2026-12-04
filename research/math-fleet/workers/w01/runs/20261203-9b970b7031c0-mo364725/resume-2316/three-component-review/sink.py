"""Independent unbounded-label enumeration using partitions of six positions plus a zero marker."""
from collections import Counter
from itertools import combinations, product
import json
from incidence import records,physical_locks,tot,EDGES
def partitions(items):
    if not items:
        yield []
        return
    a,*xs=items
    for blocks in partitions(xs):
        yield [[a],*blocks]
        for k in range(len(blocks)):
            yield [*blocks[:k],[a,*blocks[k]],*blocks[k+1:]]
def run():
    counts=Counter()
    for blocks in partitions(list(range(7))):
        labels=[0]*6
        proper=sorted([b for b in blocks if 6 not in b],key=min)
        for n,block in enumerate(proper,1):
            for k in block:labels[k]=n
        counts['partitions']+=1
        for signs in product(*[(-1,1) if x else (1,) for x in labels]):
            values=[a*b for a,b in zip(labels,signs)]
            faces=records(values)
            counts['signed']+=1
            if faces is None or any(len(g)>2 for _,_,g,_,_ in faces):continue
            allnames=tuple(range(1,len(proper)+1))
            ordinary=[]
            for _,occ,groups,_,t in faces:
                if len(occ)==2:
                    a,b=groups[t]
                    ordinary.append((a[0],b[0],bool(a[1]+b[1])))
            # All labels marked = globally pure-unit-free check. Empty names contribute the zero configuration.
            for l in range(len(allnames)+1):
                for S in combinations(allnames,l):
                    if not S and allnames:continue
                    enter=[];same=[];bad=False;mono=Counter();arc=Counter();internal=Counter();external=Counter();U=Counter()
                    for bs,occ,groups,source,target in faces:
                        if len(occ)==2:
                            U[target]+=bs*tot(groups[target]);continue
                        if len(occ)!=3:continue
                        g=groups[target]; gain=tot(g); fromS=source in S; toS=target in S
                        if fromS:
                            if not toS or abs(gain)!=len(g):bad=True;break
                            same.append([k for k,_ in g]); arc[source,target]+=1
                            if source==target:mono[target]+=bs*gain//3
                            else:internal[target]+=bs*gain//2
                        elif toS:
                            enter.append((abs(gain)==len(g),[k for k,_ in g]))
                            if source!=target:external[target]+=bs*gain//2
                        if source==target:U[source]+=bs*gain//3
                        else:U[source]+=bs*tot(groups[source])
                    if bad or not physical_locks(same,ordinary):continue
                    if len(S)==len(allnames):
                        assert not any(U.values())
                        counts['globally_locked']+=1
                    if not S:continue
                    counts['marked']+=1
                    assert not any(mono.values()) and all(x%2==0 for x in arc.values())
                    for t in S:
                        if not internal[t]:continue
                        counts['forced_exchanges']+=1
                        assert abs(internal[t])==2 and internal[t]==-external[t]
                        iset=[];eset=[]
                        for bs,occ,g,s,u in faces:
                            assert len(occ)==3 and u==t and s!=t and abs(tot(g[t]))==2
                            (iset if s in S else eset).append((g[s][0][0],tot(g[s])*tot(g[t])))
                        assert len(iset)==len(eset)==2
                        (x,g),(x2,g2)=iset; (y,k),(y2,k2)=eset
                        assert x==x2 and y==y2 and g==-g2 and k==-k2
                        assert set(EDGES[x]).isdisjoint(EDGES[y]) and all(abs(values[i])==t for i in range(6) if i not in (x,y))
                    if all(a for a,_ in enter) and physical_locks(same+[b for _,b in enter],ordinary):
                        assert all(internal[t]+external[t]==0 for t in S)
                        counts['incoming_also_locked']+=1
    return dict(counts)
if __name__=='__main__':print(json.dumps(run(),indent=2))
