"""Build the double face-poset mapping cylinder M2 <- M6 -> M3.

The two quotient maps are identity on the shared base circle.  On H1 they are
Z/6 -> Z/2 and Z/6 -> Z/3 respectively. Mayer-Vietoris gives integral
acyclicity; van Kampen gives trivial fundamental group. Recover an ordinary
positive extension if a spanning two-tree can be certified.
"""
from collections import defaultdict,deque,Counter
from itertools import combinations,permutations
from pathlib import Path
import hashlib,json,random
from join_moore import moore,signed_rows


def model():
    spaces={p:moore(p) for p in (6,2,3)}
    faces={p:sorted({s for t in T for k in range(1,4) for s in combinations(t,k)}) for p,T in spaces.items()}
    allv=[(p,s) for p in (6,2,3) for s in faces[p]];idx={key:i for i,key in enumerate(allv)}
    def mapv(i,p):
        if i<3:return i
        if i==21:return 3+3*p
        return 3+(i-3)%(3*p)
    bottom={k:set() for k in range(1,4)}
    tops={p:defaultdict(set) for p in (2,3)}
    for p,T in spaces.items():
        for t in T:
            for a in permutations(t):
                flag=tuple(tuple(sorted(a[:i])) for i in range(1,4))
                for k in range(1,4):
                    if p==6:bottom[k].add(flag[:k])
                    else:tops[p][flag[k-1]].add(flag[k-1:])
    facets=set()
    for p in (2,3):
        for k in range(1,4):
            for z in bottom[k]:
                f=tuple(sorted(mapv(i,p) for i in z[-1]))
                for w in tops[p][f]:
                    facets.add(tuple(sorted([idx[6,s] for s in z]+[idx[p,s] for s in w])))
    return allv,sorted(facets)


def reduce_tree(F,rng):
    rows=signed_rows(F);ind=list(range(len(F)));u=ind.copy();adj=defaultdict(list);chosen=[]
    def find(i):
        while i!=u[i]:u[i]=u[u[i]];i=u[i]
        return i
    items=list(rows.items());rng.shuffle(items);extras=[]
    for s,row in items:
        if len(row)==2:
            (i,a),(j,b)=row;x,y=find(i),find(j)
            if x!=y:
                u[x]=y;adj[i].append((j,-a*b));adj[j].append((i,-a*b));chosen.append(s);continue
        extras.append((s,row))
    signs={};component={};num=0
    for i in ind:
        if i in signs:continue
        signs[i]=1;component[i]=num;q=deque([i]);num+=1
        while q:
            i=q.popleft()
            for j,a in adj[i]:
                if j not in signs:signs[j]=signs[i]*a;component[j]=component[i];q.append(j)
    projected=[]
    for s,row in extras:
        z=[0]*num
        for i,a in row:z[component[i]]+=a*signs[i]
        if any(z):projected.append((s,z))
    return chosen,num,projected

if __name__=='__main__':
    V,F=model();R=signed_rows(F);print('vertices',len(V),'top',len(F),'rows',len(R),'row_degrees',Counter(map(len,R.values())),flush=True);rng=random.Random(364725)
    tree,num,rem=reduce_tree(F,rng);freq=Counter(tuple(v) for _,v in rem);print('forest',len(tree),'components',num,'extra row types',len(freq),'most_common',freq.most_common(20),flush=True)
    units={}
    for s,v in rem:
        if sum(map(abs,v))==1:
            j=next(i for i,x in enumerate(v) if x);units.setdefault(j,(s,v[j]))
    if len(units)==num:
        c={'vertices':len(V),'facets':len(F),'signed_tree_forest':[list(s) for s in tree],'unit_component_rows':[{'component':j,'row':list(s),'sign':a} for j,(s,a) in sorted(units.items())],'seed':364725,'verification':'Rebuild signed oriented incidence. The forest on all tetrahedra leaves 5 primitive signed components. Each listed remaining row is one signed unit in the quotient lattice.'};p=Path(__file__).parent/'double-cylinder-unit.json';p.write_text(json.dumps(c,separators=(',',':'))+'\n');print('UNIT minor on all',len(F),'columns',hashlib.sha256(p.read_bytes()).hexdigest())
