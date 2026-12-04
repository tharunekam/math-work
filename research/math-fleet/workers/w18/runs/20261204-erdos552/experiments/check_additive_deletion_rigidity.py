import itertools, json, random
from collections import Counter

def check(q, poly, exhaustive):
    m=q.bit_length()-1
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return c
    T=[[mul(a,b) for b in range(q)] for a in range(q)]
    assert all(len(set(T[a]))==q for a in range(1,q))
    def det(u,v):return T[u>>m][v&(q-1)]^T[u&(q-1)][v>>m]
    inv=[0]+[T[a].index(1) for a in range(1,q)]
    def direction(v):
        x,y=v>>m,v&(q-1)
        return T[y][inv[x]] if x else q
    L=[[] for _ in range(q+1)]
    for v in range(1,q*q): L[direction(v)].append(v)
    def subspaces():
        if exhaustive:
            layer={frozenset([0])}
            for k in range(m+1):
                yield from sorted(layer,key=lambda W:tuple(sorted(W)))
                if k==m:break
                layer={W|frozenset(x^v for x in W) for W in layer for v in range(1,q*q) if v not in W}
        else:
            rng=random.Random(q)
            seen={frozenset([0])}
            for k in range(1,m+1):
                for _ in range(60 if q>=64 else 200):
                    W={0}
                    while len(W)<2**k:
                        v=rng.randrange(1,q*q)
                        if v not in W:W|={x^v for x in W}
                    seen.add(frozenset(W))
            # exact coordinate subfield planes, including the infeasible square control
            for s in range(2,q,2):
                if s&(s-1):continue
                def power(x,n):
                    r=1
                    for _ in range(n):r=T[r][x]
                    return r
                S=[x for x in range(q) if power(x,s)==x]
                if len(S)==s and s*s<=q:seen.add(frozenset((x<<m)|y for x in S for y in S))
            yield from sorted(seen,key=lambda W:(len(W),tuple(sorted(W))))
    counts=Counter();max_surplus={};max_heavy={};
    for W in subspaces():
        counts['subspaces']+=1
        B=sorted(W-{0});b=len(B);w=len(W)
        r=[1+sum(v in W for v in line) for line in L]
        # directly compute removed affine neighbors, including outside vertices
        internal=0;M=[]
        for line in L:
            outside=[]
            for v in line:
                n=sum(det(v,x)==1 for x in B)
                if v in W:internal+=n
                else:outside.append(n)
            M.append(max(outside,default=0))
        assert internal%2==0
        eB=internal//2
        for C in (1,2,3,4):
            for t in (0,1):
                a=q+2-b-t
                if not 0<=a<=q+1 or (not t and a>C+1):continue
                can_del=[M[i]<=C for i in range(q+1)]
                can_keep=[M[i]<=C+1 and r[i]-1+t<=C for i in range(q+1)]
                if any(not (d or k) for d,k in zip(can_del,can_keep)):continue
                mandatory=[i for i in range(q+1) if not can_keep[i]]
                optional=[i for i in range(q+1) if can_del[i] and can_keep[i]]
                if not len(mandatory)<=a<=len(mandatory)+len(optional):continue
                counts['feasible_instances']+=1
                # Maximize b_A by deleting directions with largest W intersections.
                A=mandatory+sorted(optional,key=lambda i:(-r[i],i))[:a-len(mandatory)]
                assert len(A)==a
                bA=sum(r[i]-1 for i in A)
                surplus=(1+t)*a+bA+eB-2*(q+1)
                assert surplus<=(C+1)*q
                max_surplus[str(C)]=max(max_surplus.get(str(C),-10**20),surplus)
                if t:
                    heavy=[i for i in range(q+1) if r[i]>C]
                    assert all(r[i]**2>=w and i in A for i in heavy)
                    if len(heavy)>C+1:
                        s=r[heavy[0]]
                        assert s*s==w and all(r[i]==s for i in heavy) and len(heavy)==s+1
                        assert q>=s*s+s-1 and q>=s**3
                        assert eB==s*(s*s-1)//2 and eB<=q//2
                        counts['subfield_case']+=1
                    else:
                        assert 2*eB<=C*b+(C+1)*w
                    if C==1 and len(heavy)>1:
                        s=r[heavy[0]]
                        assert len(heavy)==s+1 and s*s==w and all(r[i]==s for i in heavy)
                        assert surplus==(s-2)*(s*s-1)//2
                        counts['exact_C1_subfield']+=1
                    max_heavy[str(C)]=max(max_heavy.get(str(C),0),len(heavy))
                else:
                    heavy=[i for i in range(q+1) if r[i]>C+1]
                    assert all(i in A for i in heavy)
                    assert 2*eB<=(C+1)*b+(C+1)*w
    return dict(q=q,exhaustive=exhaustive,counts=dict(sorted(counts.items())),max_surplus=max_surplus,max_heavy=max_heavy)

print(json.dumps([check(4,7,True),check(8,11,True),check(16,19,False),check(64,67,False)],sort_keys=True,indent=2))
