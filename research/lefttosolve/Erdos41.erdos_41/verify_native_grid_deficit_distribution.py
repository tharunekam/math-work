from itertools import combinations_with_replacement, combinations, product
from collections import Counter
from math import comb
from random import Random

counts = Counter()

def check(B, axes, T, *, verify_b3=True):
    A = list(B) + [x for axis in axes for x in axis]
    assert len(A) == len(set(A))
    if verify_b3:
        sums = [sum(t) for t in combinations_with_replacement(A, 3)]
        assert len(sums) == len(set(sums))
        counts['genuine_triples'] += len(sums)
    b0 = min(B); B = [b-b0 for b in B]; T -= 3*b0
    L = max(B); m = len(B); Bset = set(B)
    words = {sum(t): t for t in combinations(B, 3)}
    cells = {xs: words.get(T-sum(xs)) for xs in product(*axes)}
    for i, X in enumerate(axes):
        k=len(X); h=m-3*k
        if h<0: continue
        Delta=max(X)-min(X)
        others=axes[:i]+axes[i+1:]; M=1
        for Y in others: M*=len(Y)
        records=[]
        for ys in product(*others):
            u=sum(ys); present=[]; missing=[]
            for x in X:
                xs=ys[:i]+(x,)+ys[i:]
                w=cells[xs]
                if w is None: missing.append(x)
                else: present.extend(w)
            e=len(missing); H=k*(T-u)-sum(X)
            assert len(present)==len(set(present))
            C=Bset-set(present)
            assert len(C)==h+3*e
            assert H==sum(B)-sum(C)+sum(T-u-x for x in missing)
            records.append((u,e,H))
            counts['lines']+=1
        assert len({u for u,e,H in records})==M
        Z=sum(e for u,e,H in records); bound=0
        for E in range(k):
            selected=[(u,H) for u,e,H in records if e<=E]
            lo=sum(B)-h*L-E*(3*L+Delta)
            hi=sum(B)+E*(3*L+Delta)
            assert all(lo<=H<=hi for u,H in selected)
            Wnum=h*L+2*E*(3*L+Delta)
            if selected:
                assert k*(max(u for u,H in selected)-min(u for u,H in selected))<=Wnum
                counts['nonempty_thresholds']+=1
            N=len(selected)
            if 2*E<k:
                W2num=(h+6*E)*L; W2den=k-2*E
                if selected:
                    assert W2den*(max(u for u,H in selected)-min(u for u,H in selected))<=W2num
                assert N<=1+W2num//W2den
                counts['driver_free_widths']+=1
            # Anchor inequality, checked using the actual old set (in original
            # coordinates).  Its span is L.  Use the tighter empirical width
            # as well as the proved width for this exact numerical check.
            r=len(others)
            if selected and 1<=r<=3:
                actualW=max(u for u,H in selected)-min(u for u,H in selected)
                den=comb(m+2-r,3-r)
                assert N*den<=comb(3,r)*(actualW+(3-r)*L+1)
                counts['anchor_inequalities']+=1
            assert N<=min(M,1+Wnum//k)
            bound+=max(0,M-1-Wnum//k)
            if E==0 and h==0:
                assert N<=1
                if N: counts['saturated_single_lines']+=1
            counts['thresholds']+=1
        assert Z>=bound
        counts['integrated_bounds']+=1
        if bound>0: counts['nonzero_integrated_bounds']+=1
        if Z==0:
            assert k*sum(max(Y)-min(Y) for Y in others)<=min(h,3*k)*L
            if h==1: assert sum(len(Y)>=2 for Y in others)<=1
    counts['grids']+=1

def planted(k, chosen, d=4):
    # Independent formal symbols encoded in balanced base 16.  Each planted
    # old word contains two private symbols and one dependent symbol.
    # Difference of two three-site multisets can have a nonzero coefficient
    # on a dependent site only by spending all three slots on that word.
    # The common T coefficient forces another such word on the other side,
    # and independent drivers distinguish the cells.
    powers=iter(16**j for j in range(1+d*k+2*len(chosen)))
    T=next(powers); axes=[[next(powers) for j in range(k)] for i in range(d)]
    B=[]
    for cell in chosen:
        u,v=next(powers),next(powers)
        w=T-sum(axes[i][j] for i,j in enumerate(cell))-u-v
        B.extend([u,v,w])
    shift=1-min(0,min(B))
    return [b+shift for b in B], [[x+shift for x in X] for X in axes], T+(3+d)*shift

rng=Random(410041)
for d in (2,3):
    for k in (2,3,4):
        check(*planted(k,[(x,)+(0,)*(d-1) for x in range(k)],d))
        cells=list(product(range(k),repeat=d))
        check(*planted(k,rng.sample(cells,k+2),d))
for k in range(2,6):
    full_line=[(x,0,0,0) for x in range(k)]
    check(*planted(k,full_line))
    for _ in range(5):
        cells=list(product(range(k),repeat=4))
        chosen=rng.sample(cells,k+2)
        check(*planted(k,chosen))
# Tiny cubic finite donors via the first three powers over F_p and an
# integer base with no triple carries (Newton identities, p>3).
for p in (17,19,23):
    base=3*p
    A=[x+base*(x*x%p)+base*base*(x*x*x%p) for x in range(p)]
    for _ in range(5):
        rng.shuffle(A)
        axes=[A[2*i:2*i+2] for i in range(4)]; B=A[8:]
        Tvalues={sum(xs)+sum(w) for xs in product(*axes) for w in combinations(B,3)}
        for T in rng.sample(sorted(Tvalues),min(20,len(Tvalues))):
            check(B,axes,T)
# The nonzero integrated bound can be exercised without a large cubic donor:
# a synthetic exact B3 row with m=3k and one saturated line always has
# N(0)<=1 and hence contributes at least M-1 to the missing-cell bound.
assert counts['saturated_single_lines']>=4
assert counts['nonzero_integrated_bounds']>=4
print(dict(counts))

def signed_check(pools,axes,T,eps,delta):
    A=[b for B in pools for b in B]+[x for X in axes for x in X]
    assert len(A)==len(set(A))
    sums=[sum(t) for t in combinations_with_replacement(A,3)]
    assert len(sums)==len(set(sums)); counts['signed_genuine_triples']+=len(sums)
    wordmap={sum(e*b for e,b in zip(eps,w)):w for w in product(*pools)}
    assert len(wordmap)==len(pools[0])*len(pools[1])*len(pools[2])
    cells={xs:wordmap.get(T-sum(e*x for e,x in zip(delta,xs))) for xs in product(*axes)}
    for i,X in enumerate(axes):
        k=len(X); r=len(axes)-1
        others=axes[:i]+axes[i+1:]; ds=delta[:i]+delta[i+1:]
        if any(len(B)<k for B in pools): continue
        records=[]
        for ys in product(*others):
            u=sum(e*y for e,y in zip(ds,ys))
            filled={x:cells[ys[:i]+(x,)+ys[i:]] for x in X if cells[ys[:i]+(x,)+ys[i:]] is not None}
            for l in range(3): assert len({w[l] for w in filled.values()})==len(filled)
            records.append((u,ys,filled)); counts['signed_lines']+=1
        assert len({u for u,ys,f in records})==len(records)
        L=[max(B)-min(B) for B in pools]; q=ds.count(-1)
        H=A; R=max(H)-min(H)
        for E in range((k+1)//2):
            good=[(u,ys,f) for u,ys,f in records if k-len(f)<=E]
            if not good: continue
            Wnum=sum((len(B)-k+2*E)*l for B,l in zip(pools,L)); Wden=k-2*E
            W=max(u for u,ys,f in good)-min(u for u,ys,f in good)
            assert Wden*W<=Wnum
            assert len(good)<=1+Wnum//Wden
            # Enumerate actual proper signed output fibres, including overlaps
            # of the anchor with positive and negative driver sites.
            fibres=Counter()
            for u,ys,f in good:
                neg={y for y,e in zip(ys,ds) if e==-1}
                for word in combinations_with_replacement(sorted(set(H)-neg),3-r):
                    fibres[u+sum(word)]+=1
            assert max(fibres.values())<=comb(3-q,r-q)
            assert len(good)*comb(len(H)-q+2-r,3-r)<=comb(3-q,r-q)*(W+(3-r)*R+1)
            counts['signed_anchor_checks']+=1
            if len(good)>1: counts['signed_multiline_checks']+=1
            if E==0 and all(len(B)==k for B in pools):
                assert len(good)==1; counts['signed_saturated_lines']+=1
        counts['signed_axis_checks']+=1

def signed_planted(k,d,eps,delta,chosen=None):
    if chosen is None: chosen=[(j,)+(0,)*(d-1) for j in range(k)]
    powers=iter(16**j for j in range(1+d*k+2*len(chosen)))
    T=next(powers); axes=[[next(powers) for j in range(k)] for i in range(d)]
    pools=[[],[],[]]
    for cell in chosen:
        u,v=next(powers),next(powers)
        xs=[X[j] for X,j in zip(axes,cell)]
        w=eps[2]*(T-sum(e*x for e,x in zip(delta,xs))-eps[0]*u-eps[1]*v)
        pools[0].append(u); pools[1].append(v); pools[2].append(w)
    # Signed formal construction is not automatically B3 for arbitrary signs:
    # the regression checks it directly before relying on it.
    shift=1-min(0,min(b for B in pools for b in B))
    return [[b+shift for b in B] for B in pools], [[x+shift for x in X] for X in axes], T+(sum(eps)+sum(delta))*shift

# For arbitrary signs, planting a relation may itself be a short equality
# when the total balance is too small. Use genuine moment-curve donors for
# general signs, and a directly certified donor for each planted case.
for d in (2,3,4):
    for eps in ((1,1,1),(1,1,-1)):
        for delta in (tuple([1]*d),tuple((-1 if i%2 else 1) for i in range(d))):
            P,X,T=signed_planted(3,d,eps,delta)
            A=[b for B in P for b in B]+[x for Y in X for x in Y]
            vals=[sum(t) for t in combinations_with_replacement(A,3)]
            if len(vals)==len(set(vals)):
                signed_check(P,X,T,eps,delta)
            else:
                counts['rejected_signed_plants']+=1
for p in (17,19):
    base=3*p
    A=[x+base*(x*x%p)+base*base*(x*x*x%p) for x in range(p)]
    for d in (2,3,4):
        for _ in range(4):
            rng.shuffle(A); axes=[A[2*i:2*i+2] for i in range(d)]; P=[A[2*d+2*l:2*d+2*l+2] for l in range(3)]
            eps=(1,1,-1); delta=tuple(rng.choice((-1,1)) for _ in range(d))
            for xs in product(*axes):
                w=tuple(rng.choice(B) for B in P)
                T=sum(e*x for e,x in zip(delta,xs))+sum(e*b for e,b in zip(eps,w))
                signed_check(P,axes,T,eps,delta)
for d in (2,3,4):
    for eps in ((1,1,1),(1,1,-1)):
        for delta in (tuple([1]*d),tuple((-1 if i%2 else 1) for i in range(d))):
            chosen=[(x,y)+(0,)*(d-2) for x in (0,1) for y in range(3)]
            P,X,T=signed_planted(3,d,eps,delta,chosen)
            A=[b for B in P for b in B]+[x for Y in X for x in Y]
            vals=[sum(t) for t in combinations_with_replacement(A,3)]
            if len(vals)==len(set(vals)):
                signed_check(P,X,T,eps,delta)
            else:
                counts['rejected_signed_plants']+=1
assert counts['signed_multiline_checks']>0
assert counts['signed_anchor_checks']>0
assert counts['signed_saturated_lines']>0
print(dict(counts))
