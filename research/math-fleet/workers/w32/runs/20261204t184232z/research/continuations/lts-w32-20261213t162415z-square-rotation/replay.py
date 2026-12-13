from itertools import product
from collections import defaultdict, Counter
from math import gcd
import json

GAMMAS = [(3,2),(4,1),(5,2),(6,1),(5,4),(7,2),(6,5),(10,1),(10,3),(15,28),(22,23)]
def mul(z,w):
    a,b=z; c,d=w
    return a*c-b*d,a*d+b*c
def conj(z): return z[0],-z[1]
def norm(z): return z[0]**2+z[1]**2
def prod(gs):
    z=(1,0)
    for g in gs: z=mul(z,g)
    return z
def sub(z,w): return z[0]-w[0],z[1]-w[1]
def key(d):
    z=list(zip(d[::2],d[1::2]))
    return (sum(map(norm,z)),tuple(mul(z[i],conj(z[j])) for j in range(len(z)) for i in range(j)))

def cases():
    for inds in [(0,1),(0,2),(1,2),(3,4),(3,5),(4,6),(0,1,2),(0,2,3),(1,3,4),(2,4,5),(3,5,6)]:
        for m in range(1<<(len(inds)-1)): yield 1,tuple((i,) for i in inds),m
    for inds in [(3,4),(4,5),(5,6)]:
        for m in range(2): yield 2,tuple((i,) for i in inds),m
    for m in range(4): yield 1,((0,1),(7,8),(9,10)),m

def run(r,groups,mask):
    k=len(groups); gs=[prod(GAMMAS[i] for i in g) for g in groups]
    gs=[conj(g) if j and mask>>(j-1)&1 else g for j,g in enumerate(gs)]
    G=prod(gs); P=norm(G); ws=[]
    for g in gs:
        u,v=mul(G,mul(conj(g),conj(g))); q=norm(g)
        assert u%q==v%q==0
        ws.append((u//q,v//q))
    def embed(d):
        ts=[mul(z,w) for z,w in zip(zip(d[::2],d[1::2]),ws)]
        return sum(t[0] for t in ts),sum(t[1] for t in ts)
    A=[]; B=[]
    for d in product(range(-r,r+1),repeat=2*k):
        if any(d): (B if sum(d)%2 else A).append(d)
    n=len(A); assert len(B)==n
    AA=list(map(embed,A)); BB=list(map(embed,B))
    assert len(set(AA+BB))==2*n
    radius2=max(map(norm,AA+BB)); assert radius2<P*P
    f={}; vector_palette=set()
    for d in product(range(-2*r,2*r+1),repeat=2*k):
        if sum(d)%2:
            f[d]=key(d); vector_palette.add(norm(embed(d)))
    if r==1:
        assert len(set(f.values()))==(25**k-1-5**k+(-3)**k)//8-36*k*(k-1)//2-2*(k-1)
    palette=set(); pinned=[[] for _ in range(2)]; unit=[]; merger_sum=0
    seed=(r==1 and groups==((0,),(1,),(2,)) and mask==0)
    label_counts=[Counter(),Counter()]; witness=None; max_formal=0; max_label_pins=None
    for side,(left,right,LL,RR) in enumerate([(A,B,AA,BB),(B,A,BB,AA)]):
        for i,x in enumerate(LL):
            labels=defaultdict(dict); c=0
            for j,y in enumerate(RR):
                L=norm(sub(x,y)); assert L>0
                d=tuple(a-b for a,b in zip(left[i],right[j])); fkey=f[d]
                labels[L].setdefault(fkey,j)
                c+=L==P
            palette.update(labels); unit.append(c)
            extra=sum(len(v)-1 for v in labels.values()); merger_sum+=extra; pinned[side].append(extra)
            if seed:
                for L,v in labels.items():
                    if len(v)>1: label_counts[side][L]+=1
                    if len(v)>max_formal:
                        max_formal=len(v)
                        witness={'side':side,'pin_word':left[i],'pin_xy':x,'target_words':[right[j] for j in v.values()], 'targets_xy':[RR[j] for j in v.values()], 'L':L,'distinct_formal_keys':len(v)}
    assert palette==vector_palette and min(unit)>=2*k-1 and gcd(*palette)==1
    if seed:
        best=max(set(label_counts[0])|set(label_counts[1]),key=lambda L:(min(label_counts[0][L],label_counts[1][L]),label_counts[0][L]+label_counts[1][L],-L))
        max_label_pins={'L':best,'pins_A':label_counts[0][best],'pins_B':label_counts[1][best],'unit_label_extra_pins':[c[P] for c in label_counts]}
    row=[r,[list(g) for g in groups],mask,n,str(P),str(radius2),len(palette),len(set(f.values())),min(unit),max(unit),sum(x>0 for x in pinned[0]),sum(x>0 for x in pinned[1]),merger_sum,n*n,len(f)]
    return row,witness,max_label_pins

def main():
    rows=[]; seed=None
    for r,groups,mask in cases():
        row,witness,label=run(r,groups,mask); rows.append(row)
        if witness: seed={'max_fiber':witness,'most_shared_label':label}
    payload=json.dumps(rows,separators=(',',':'))
    h=14695981039346656037
    for b in payload.encode(): h=((h^b)*1099511628211)&((1<<64)-1)
    out={'cases':len(rows),'edges_per_direction':sum(r[-2] for r in rows),'canonical_fnv1a64':f'{h:016x}','seed':seed,'rows':rows}
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__': main()
