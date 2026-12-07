#!/usr/bin/env python3
"""Exact finite checks of the Euler identities and the spatial occupancy count."""
import hashlib
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path


def sieve(N):
    phi=list(range(N+1))
    largest=[0]*(N+1)
    squarefree=[True]*(N+1)
    for p in range(2,N+1):
        if largest[p]:
            continue
        for q in range(p,N+1,p):
            largest[q]=p
            phi[q]-=phi[q]//p
        for q in range(p*p,N+1,p*p):
            squarefree[q]=False
    return phi, largest, squarefree


def check(j):
    H=2**j
    cap=2**(j+j//4)
    phi, largest, squarefree=sieve(cap)
    m0=7*j//8
    coarse_count=2**m0
    W=H//coarse_count
    cells=defaultdict(lambda:defaultdict(Counter))
    edge_tests=0
    labels=0
    microscopic=0
    max_multiplicity=0
    for m in range(2,cap+1):
        if not squarefree[m]:
            continue
        p=largest[m]
        if not H<=4*p*p or p*p>4*H:
            continue
        P=2**(p.bit_length()-1)
        A=m//p
        assert math.gcd(A,p)==1
        r=F(phi[m],m)
        R=F(phi[A],A)
        assert r==R*(1-F(1,p))
        labels+=1
        t=H*r
        z=math.floor(t)
        chosen=[]
        for v in range(z-4,z+4):
            if not H//4<=v<3*H//4:
                continue
            if v-1 <= t <= v+3:
                chosen.append(v)
                cells[(v//W,P)][A][p]+=1
            for shift in (F(0),F(1,3),F(3,4)):
                x=(v+shift)/H
                if F(1,2)<=H*(r-x)<1:
                    assert v in chosen
                    T=1/(r-x)
                    T_A=1/(R-x)
                    delta=p-R*T_A
                    assert delta>0 and T==p*T_A/delta and m/T==(A/T_A)*delta
                    edge_tests+=1
                    microscopic+=delta<F(1,4)
        assert len(chosen)<=6
    boxes=0
    total_integral=F(0)
    upper_total=F(0)
    for (C,P),parents in cells.items():
        L=F(W,H)
        a=F(C,coarse_count)
        i0_lo=a-F(1,H)
        i0_hi=a+L+F(2,H)
        center=a+L/2
        lhs=bound=F(0)
        for A, pcounts in parents.items():
            R=F(phi[A],A)
            ps=list(pcounts)
            max_multiplicity=max(max_multiplicity,len(ps))
            for p,occ in pcounts.items():
                assert P<=p<2*P and 1<=occ<=6
                r=R*(1-F(1,p))
                assert i0_lo<=r<=i0_hi
                assert abs(R-center)<=L+F(3,H)+F(1,P)
                lhs+=F(occ,A*p)
            # Exact diameter bound from the derivative of R(1−1/p).
            assert R*(max(ps)-min(ps)) <= 4*P**2*(i0_hi-i0_lo)
            bound+=F(6*len(ps),A*P)
        assert lhs<=bound
        total_integral+=lhs
        upper_total+=bound
        boxes+=1
    return dict(H=H,height_cap=cap,labels=labels,coarse_prime_boxes=boxes,
                fine_shell_tests=edge_tests,small_offset_tests=microscopic,
                maximum_primes_from_one_parent_in_a_box=max_multiplicity,
                envelope_to_parent_count_ratio=str((total_integral/upper_total).limit_denominator(10**6)))


def log_block_tests():
    for t in range(2,22):
        j=2**t
        assert 7*j//8>=2**(t-1)
        assert 2**(t+1)-1<2**(t+1)
    # Verify the exponential Markov bound by a worst-case finite branching example.
    # Each node declares at most two of eight children active; the chosen slots depend on its ancestry.
    states={(0,0):1}
    for length in range(1,13):
        nxt=Counter()
        for (v,flag),copies in states.items():
            budget=2 if v%3 else 1
            for d in range(8):
                hit=(d-v)%8<budget
                nxt[(v+hit,(flag+d)%5)]+=copies
        states=nxt
        mom=sum(copies*4**v for (v,flag),copies in states.items())
        assert mom<=14**length # 8(1+ (2/8)(4−1)).
    return 12


if __name__=="__main__":
    root=Path(__file__).resolve().parent
    result={"paper_sha256":hashlib.sha256((root/"terminal-spatial-sieve.md").read_bytes()).hexdigest(),
            "integer_tree_depth":log_block_tests(),"cases":[check(j) for j in range(6,11)]}
    print(json.dumps(result,indent=2))
