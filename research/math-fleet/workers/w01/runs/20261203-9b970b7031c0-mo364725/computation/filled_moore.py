"""Triangulated mapping cone of a generator S² -> M(Z/2,1) union M(Z/3,1).

Tile the sphere by two triangular disks and three bigons. All six separating
edges are subdivided into three segments. The bigons and triangles wrap the
common target base respectively twice and three times; their fundamental
cycle maps to (3,-2), hence the cone is integrally acyclic.
"""
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations
import json,random,hashlib
from pathlib import Path
from join_moore import signed_rows
from double_cylinder import reduce_tree


def disk(B,U,C):
    n=len(B);out=[]
    for i in range(n):
        j=(i+1)%n;out.extend(tuple(sorted(x)) for x in [(B[i],B[j],U[j]),(B[i],U[i],U[j]),(C,U[i],U[j])]);
    return out


def source_target():
    image={0:0,1:0,2:0};src=[];target=[];nextv=3;red=[];blue=[]
    for j in range(3):
        k=(j+1)%3
        red.append((j,nextv,nextv+1,k));blue.append((k,nextv+2,nextv+3,j));image.update({nextv:1,nextv+1:2,nextv+2:1,nextv+3:2});nextv+=4
    tiles=[[red[i],blue[i]] for i in range(3)]+[red,[blue[i] for i in (2,1,0)]]
    for arcs in tiles:
        p=len(arcs);B=sum((list(a[:-1]) for a in arcs),[]);n=len(B);U=list(range(nextv,nextv+n));C=nextv+n;nextv+=n+1
        offset=3 if p==2 else 10
        for i,u in enumerate(U):image[u]=offset+i
        image[C]=offset+n
        assert [image[b] for b in B]==[i%3 for i in range(n)]
        src.extend(disk(B,U,C));target.extend(disk([image[b] for b in B],[image[u] for u in U],image[C]))
    F=sorted(set(src));D=sorted(set(target));assert len(F)==108 and len(D)==45
    assert set(map(len,signed_rows(F).values()))=={2}
    return F,D,image


def complex3():
    S,D,imap=source_target();spaces=[S,D];faces=[sorted({s for t in T for k in range(1,4) for s in combinations(t,k)}) for T in spaces];V=[(p,s) for p in [0,1] for s in faces[p]];idx={v:i for i,v in enumerate(V)};cone=len(V);V.append(('cone',()));bottom={k:set() for k in range(1,4)};top=defaultdict(set)
    for p,T in enumerate(spaces):
        for t in T:
            for a in permutations(t):
                flag=tuple(tuple(sorted(a[:i])) for i in range(1,4))
                for k in range(1,4):
                    if p==0:bottom[k].add(flag[:k])
                    else:top[flag[k-1]].add(flag[k-1:])
    fac=set()
    for k in range(1,4):
        for z in bottom[k]:
            f=tuple(sorted(imap[i] for i in z[-1]));Z=[idx[0,s] for s in z]
            for w in top[f]:fac.add(tuple(sorted(Z+[idx[1,s] for s in w])))
            if k==3:fac.add(tuple(sorted(Z+[cone])))
    return V,sorted(fac)


def solve():
    V,F=complex3();R=signed_rows(F);print('vertices',len(V),'top',len(F),'rows',len(R),'degrees',Counter(map(len,R.values())),flush=True);rng=random.Random(364725)
    for trial in range(20):
        tree,num,extra=reduce_tree(F,rng);freq=Counter(tuple(v) for _,v in extra);units={}
        for s,v in extra:
            if sum(map(abs,v))==1:
                i=next(i for i,a in enumerate(v) if a);units.setdefault(i,(s,v[i]))
        if len(units)==num:
            c={'vertices':len(V),'facets':len(F),'trial':trial,'seed':364725,'forest':tree,'unit_rows':sorted(units.items())};d=Path(__file__).parent/'filled-moore-unit.json';d.write_text(json.dumps(c,separators=(',',':'))+'\n');print('UNIT',len(tree),'+',num,'trial',trial,hashlib.sha256(d.read_bytes()).hexdigest());return
        if trial==0:print('forest',len(tree),'components',num,'extra types',len(freq),'most common',freq.most_common(9))
    print('No singleton signed-forest completion; test alternative row choices.')

if __name__=='__main__':solve()
