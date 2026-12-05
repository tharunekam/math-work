"""Exact finite replays of the line orbit and the colored-label bound."""
from collections import Counter
from itertools import combinations, product
import json


def check_field(p):
    # Represent F_p[s]/(s^2 - c) by a+p*b for odd prime p.
    c = next(i for i in range(2, p) if pow(i, (p - 1) // 2, p) == p - 1)
    V = p*p-1
    def mul(x, y):
        a,b = x%p,x//p
        d,e = y%p,y//p
        return (a*d+c*b*e)%p + p*((a*e+b*d)%p)
    def powers(g):
        x=1
        out=[]
        while not out or x!=1:
            out.append(x)
            x=mul(x,g)
        return out
    for generator in range(2,V+1):
        pw=powers(generator)
        if len(pw)==V:
            break
    log={x:i for i,x in enumerate(pw)}
    D=frozenset(log[p+a] for a in range(p))
    translates={frozenset((x+t)%V for x in D) for t in range(V)}
    geometric=set()
    for direction in range(1,V+1):
        for point in range(1,V+1):
            def add(x,y):
                return (x%p+y%p)%p + p*((x//p+y//p)%p)
            line=frozenset(add(point,mul(direction,z)) for z in range(p))
            if 0 not in line:
                geometric.add(frozenset(log[x] for x in line))
    assert len(geometric)==V and geometric==translates
    assert frozenset(p*x%V for x in D) in translates
    diffs=[(x-y)%V for x in D for y in D if x!=y]
    assert len(diffs)==len(set(diffs))
    return dict(q=p,period=V,generator=generator,nonresidue=c,verified_lines=V)


def binary_field(q, poly):
    V=q*q-1
    order=V+1
    def mul(a,b):
        result=0
        while b:
            if b&1:
                result^=a
            b>>=1
            a<<=1
            if a&order:
                a^=poly
        return result
    powers=[]
    x=1
    for _ in range(V):
        powers.append(x)
        x=mul(x,2)
    assert x==1 and len(set(powers))==V
    log={y:i for i,y in enumerate(powers)}
    subfield=[0]+[powers[t] for t in range(0,V,q+1)]
    assert len(subfield)==q and all(x^y in subfield for x in subfield for y in subfield)
    D=frozenset(log[2^a] for a in subfield)
    translated={frozenset((x+t)%V for x in D) for t in range(V)}
    lines=set()
    for direction in powers[:q+1]:
        vector_space=[mul(direction,x) for x in subfield]
        other_dir=mul(direction,2)
        for scalar in subfield[1:]:
            base=mul(scalar,other_dir)
            line=frozenset(log[base^x] for x in vector_space)
            lines.add(line)
    assert lines==translated and len(lines)==V
    assert frozenset(2*x%V for x in D) in translated
    diffs=[(x-y)%V for x in D for y in D if x!=y]
    assert len(diffs)==len(set(diffs))
    return dict(q=q,period=V,primitive_polynomial=hex(poly),verified_lines=V)


def check_charts():
    # Test all Sidon subsets with at least four marks in 14 sites,
    # every split into two sets with at least two marks, and all relative
    # phases/reflections. The candidate pool D can be taken to be the
    # union of the observed canonical labels.
    counts=Counter()
    examples={}
    for k in range(4,7):
        for tails in combinations(range(1,14),k-1):
            A=(0,)+tails
            diff=[y-x for x,y in combinations(A,2)]
            if len(set(diff))!=len(diff):
                continue
            counts["rulers"]+=1
            for colors in range(1,1<<k,2):
                a=[x for j,x in enumerate(A) if colors>>j&1]
                b=[x for j,x in enumerate(A) if not colors>>j&1]
                if min(len(a),len(b))<2:
                    continue
                W1=a[-1]-a[0]+1
                W2=b[-1]-b[0]+1
                for V in (3,5,7,11):
                    cap=(W1+W2-2)//V+1
                    dupcap=(max(W1,W2)-1)//V
                    ca={x%V for x in a}
                    for s,t in product((-1,1),range(V)):
                        cb={(s*x+t)%V for x in b}
                        na,nb=len(ca),len(cb)
                        overlap=len(ca & cb)
                        dups=k-na-nb
                        assert dups<=dupcap and overlap<=cap
                        assert k<=len(ca|cb)+dupcap+cap
                        counts["phase_reflection_tests"]+=1
                        if overlap:
                            counts["positive_overlaps"]+=1
                        if dups:
                            counts["noninjective_lifts"]+=1
                        if overlap==cap>=2:
                            counts["sharp_pair_bounds"]+=1
                            examples.setdefault(str(cap),dict(period=V,a=a,b=b,sign=s,phase=t,shared_labels=sorted(ca&cb)))
    return dict(counts=counts,sharp_examples=examples)


def family(q):
    m=q+2
    V=q*q-1
    W=m*m
    within=(W-1)//V
    cross=1+(2*W-2)//V
    maximal=q+6*cross+within
    pieces=1
    # 2q lies in the target by Bose at prime power 2q.
    while q+pieces*(pieces-1)//2*cross+within<2*q:
        pieces+=1
    return dict(q=q,m=m,small_width=W,period=V,four_piece_upper=maximal,
                Bose_lower_at_2m=2*q,loss_at_least=2*q-maximal,
                charts_needed_for_2q=pieces)


if __name__=="__main__":
    print(json.dumps(dict(fields=[check_field(p) for p in [3,5,7,11,13]],
                          binary_fields=[binary_field(q,c) for q,c in
                                         [(4,0x13),(8,0x43),(16,0x11d),(32,0x409)]],
                          colored_replay=check_charts(),
                          composite_parameters=[family(2**e) for e in (5,8,10,14,20)]),
                     indent=2))
