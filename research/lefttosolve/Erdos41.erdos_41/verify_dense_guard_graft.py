"""Exact regressions for dense guard grafts; no asymptotic or Lean certification."""
from itertools import combinations, combinations_with_replacement
from math import isqrt
from collections import Counter
import random


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def nextprime(n):
    while not prime(n): n += 1
    return n


def b3(A):
    sums = set()
    for t in combinations_with_replacement(A, 3):
        s = sum(t)
        assert s not in sums, (A,t,s)
        sums.add(s)
    return len(sums)


def gaps(A):
    return {b-a for a,b in combinations(sorted(A), 2)}


def chart(p, R):
    L=4*p
    roots={}
    for x in range(1,p): roots.setdefault(x*x % p, []).append(x)
    f=lambda x: x*x%p+L*x+L*L*(x*x*x%p)
    A=sorted(f(x) for r,xs in roots.items() for x in (xs if r in R else xs[:1]))
    assert len(A)==(p-1)//2+len(R)
    return A,{r:tuple(f(x) for x in xs) for r,xs in roots.items() if r in R}


def candidates(p,s):
    Q={x*x%p for x in range(1,p)}
    return [r for r in sorted(Q) if r+s in Q]


def plant(p,S,W,k):
    R=set(); records=[]
    for s in S:
        for _ in range(k):
            for r in candidates(p,s):
                new={r,r+s}
                if not (new & R) and not any(abs(a-b) in W for a in new for b in R):
                    assert s not in W
                    R.update(new);records.append((s,r));break
            else: raise AssertionError((p,S,W,k))
    assert len(R)==2*len(records)
    assert not gaps(R) & W
    return R,records


def verify_short(p,A,roots):
    # Every small pair-sum defect, including repeated site records, has the exact classification.
    D=sorted((a+b,a,b) for a,b in combinations_with_replacement(A,2))
    expect={frozenset((tuple(sorted(x)),tuple(sorted(y)))) for r,x in roots.items() for s,y in roots.items() if r<s and 2*(s-r)<p}
    seen=set(); checks=0
    for i,(v,a,b) in enumerate(D):
        j=i+1
        while j<len(D) and D[j][0]-v<p:
            w,c,d=D[j]; assert w!=v
            seen.add(frozenset(((a,b),(c,d))))
            j+=1;checks+=1
    assert seen==expect
    assert all(b-a>=p for a,b in zip(A,A[1:]))
    return checks


def greedy_old(rng,n,limit):
    A=[]
    for a in rng.sample(range(limit),limit):
        B=sorted(A+[a]); ss=[sum(t) for t in combinations_with_replacement(B,3)]
        if len(ss)==len(set(ss)): A=B
        if len(A)==n: return A
    return sorted([0]+[4**i for i in range(n-1)]) 


def main():
    rng=random.Random(48)
    out=Counter()
    # Exact quadratic-residue counting, also verify ordinary non-wrapping bound.
    for p in [q for q in range(5,500) if prime(q)]:
        Q={x*x%p for x in range(1,p)}
        ch=lambda x: 0 if x%p==0 else (1 if x%p in Q else -1)
        for s in range(1,p):
            got=sum((r+s)%p in Q for r in Q)
            assert 4*got==p-3-ch(s)-ch(-s)
            if p>=8*(s+2): assert 8*len(candidates(p,s))>=p
            out['quadratic residue identities']+=1
    # Use complete triple-sum checks at moderate p. Test every possible choice of both roots for p<=11.
    for p in [5,7,11]:
        Q=sorted({x*x%p for x in range(1,p)})
        for mask in range(1<<len(Q)):
            R={r for i,r in enumerate(Q) if mask>>i&1};A,roots=chart(p,R)
            out['triple sums']+=b3(A)
            out['short defects']+=verify_short(p,A,roots)
            out['all subsets']+=1
    # Mixed old/new exact B3 audits with planted targets; use one guard per target (or more),
    # beyond what the deliberately conservative general lower bound guarantees at these sizes.
    for _ in range(36):
        old=greedy_old(rng,rng.randint(2,5),rng.randint(10,30))
        W={g//2 for g in gaps(old) if g%2==0}
        S=rng.sample([i for i in range(1,7) if i not in W],min(2,len(set(range(1,7))-W)))
        p=nextprime(max(67,2*(max(old)-min(old))+1,8*(max(S,default=0)+2)))
        # If a tiny prime happens to have too few candidates after exclusions, choose another.
        for tries in range(15):
            try: R,recs=plant(p,S,W,2);break
            except AssertionError: p=nextprime(p+1)
        else: raise AssertionError('plant')
        A,roots=chart(p,R)
        out['short defects']+=verify_short(p,A,roots)
        E=max(([a//2 for a in old if a%2==par] for par in [0,1]),key=len)
        packed={r+e for r in R for e in E}
        assert len(packed)==len(R)*len(E)
        assert len(packed)<=p-1+max(E)-min(E)
        assert 4*len(packed)<5*p
        stripped,emptyroots=chart(p,set())
        assert not verify_short(p,stripped,emptyroots)
        out['adaptive stripping checks']+=1
        out['old translate packing entries']+=len(packed)
        assert len(A)>=(p-1)//2
        used=set()
        for s,r in recs:
            a=roots[r];b=roots[r+s]
            assert len(set(a+b))==4 and sum(b)-sum(a)==2*s
            assert not (set(a+b)&used);used.update(a+b)
            out['disjoint guards']+=1
        M=100*p**3
        out['triple sums']+=b3(sorted(old+[M+a for a in A]))
        out['mixed extensions']+=1
    # Verify the guaranteed positive k for larger p without enumerating O(p^3) triples.
    for p in [4099,5003,10007,15013]:
        assert prime(p)
        for S,W in [([1,3],{2,5,6}),([2],{1,3,7,8}),([1,4,9],set())]:
            k=p//(64*len(S)*(1+2*len(W)))
            R,recs=plant(p,S,W,k);assert len(recs)==k*len(S)
            A,roots=chart(p,R)
            assert len(A)>=(p-1)//2 and max(A)<21*p**3
            for s,r in recs: assert sum(roots[r+s])-sum(roots[r])==2*s
            out['guaranteed guards']+=len(recs)
            out['large charts']+=1
    # Planted parity classes and genuine folded collisions, including overlap with guard.
    for p in [17,23,31,43]:
        Q=sorted({x*x%p for x in range(1,p)})
        for r,s in combinations(Q,2):
            A,roots=chart(p,{r,s});a,b=roots[s];c,d=roots[r];t=2*(s-r)
            for M in [1,2,5,9]:
                for sign in [-1,1]:
                    g=tuple(sign*M*x+100*M*p**3 for x in [a,b,c,d]);aa,bb,cc,dd=g
                    if sign<0: aa,bb,cc,dd=cc,dd,aa,bb
                    assert aa+bb-cc-dd==M*t
                    for lo in [0,aa-M*t,cc,aa]:
                        hi=lo+M*t
                        assert aa+bb+lo==cc+dd+hi
                        assert sorted((aa,bb,lo))!=sorted((cc,dd,hi))
                        out['fold guard collisions']+=1
    print(dict(out))

if __name__=='__main__': main()
