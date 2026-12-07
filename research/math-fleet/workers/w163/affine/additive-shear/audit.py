"""Independent rank checks for arbitrary additive shears."""
from itertools import combinations, product
from collections import Counter
import random,json

def rank(rows):
    piv={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j not in piv:piv[j]=r;break
            r^=piv[j]
    return len(piv)

def graph_components(adj):
    seen=set();c=0
    for s in range(len(adj)):
        if s in seen:continue
        c+=1;seen.add(s);todo=[s]
        for v in todo:
            for w in adj[v]-seen:seen.add(w);todo.append(w)
    return c

def plane(a,b,c):return tuple(sorted((a^b,a^c,b^c)))

counts=Counter();special={}
for d,p in [(1,3),(2,7),(3,11),(4,19),(5,37),(6,67)]:
    q=1<<d
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x&q:x^=p
        return z
    cube=[mul(mul(x,x),x) for x in range(q)]
    edge_table=[{} for _ in range(q)]
    for s,t in combinations(range(q),2):
        a=s^t;v=mul(mul(s,t),a)
        assert v not in edge_table[a]
        edge_table[a][v]=(s,t)
    rng=random.Random(163+d)
    cases=list(product(range(q),repeat=d)) if d<=3 else [tuple(rng.randrange(q) for _ in range(d)) for _ in range(180 if d<=5 else 80)]
    cases.extend(tuple(mul(l,1<<i) for i in range(d)) for l in range(q))
    if d==4:cases.append((10,2,0,13))
    for basis in cases:
        L=[0]*q
        for a in range(1,q):L[a]=L[a^(a&-a)]^basis[(a&-a).bit_length()-1]
        edges=[(a,*edge_table[a][L[a]]) for a in range(1,q) if L[a] in edge_table[a]]
        adj=[set() for _ in range(q)]
        for a,s,t in edges:adj[s].add(t);adj[t].add(s)
        assert len(edges)<=q-1
        h=[len(x)+1 for x in adj]
        assert all(v&(v-1)==0 for v in h)
        for s in range(q):
            K={s^t for t in adj[s]}|{0}
            assert K=={a for a in range(q) if L[a]==mul(mul(a,s),a^s)}
            for t in adj[s]:assert not adj[s]&adj[t]
        for s,t in combinations(range(q),2):assert len(adj[s]&adj[t])<=1
        B=[x*q+cube[x] for x in range(q)]
        C=[x*q+(cube[x]^L[x]) for x in range(q)]
        J={};M=[];R=[]
        for a,s,t in edges:
            for x in range(q):
                y=x^a
                if x>=y:continue
                z=B[x]^B[y];assert z==C[x^s]^C[x^t] and z not in J
                J[z]=len(J)
                M.append((1<<x)^(1<<y)^(1<<(q+(x^s)))^(1<<(q+(x^t))))
                R.append((1<<(s*q+x))^(1<<(s*q+y))^(1<<(t*q+x))^(1<<(t*q+y)))
        j=len(J);rm=rank(M);rr=rank(R);S=sum(q-q//v for v in h)
        delta=S-rm-rr
        assert 0<=delta and 2*rr>=S and 16*(delta+rm)<=5*q*q-2*q
        c=graph_components(adj)
        assert rr>=(q-c)*(q//2)
        if len(edges)==q-c:
            assert rr==j and 4*(delta+rm)<=q*q
            counts['forests']+=1
        else:
            counts['cyclic_graphs']+=1
        if d<=5:
            db={x^y for x,y in combinations(B,2)};dc={x^y for x,y in combinations(C,2)}
            assert db&dc==set(J)
            pb={plane(*t) for t in combinations(B,3)};pc={plane(*t) for t in combinations(C,3)}
            I=pb&pc
            direct=rank(sum(1<<J[z] for z in t) for t in I)
            assert direct==2*j-S-(j-rr)
            assert delta==j-rm-direct
            countI=q*sum((v-1)*(v-2)//6 for v in h) # only powers of 2: products divisible by 6
            assert len(I)==countI
            counts['direct_plane_checks']+=len(pb)+len(pc)
            counts['direct_common_plane_ranks']+=1
        if d==4 and basis==(10,2,0,13):
            assert delta==38 and rm==22 and rr==72 and Counter(h)=={2:15,4:1}
            special['F16_star_matching']={'basis':list(basis),'delta':delta,'joint_cut_rank':rm,'corner_rank':rr}
        counts['maps']+=1;counts['shared_edges']+=j;counts['translation_pairs']+=q*(q-1)//2
        counts['kernel_checks']+=q*q
print(json.dumps({'counts':dict(sorted(counts.items())), 'special':special},sort_keys=True))
