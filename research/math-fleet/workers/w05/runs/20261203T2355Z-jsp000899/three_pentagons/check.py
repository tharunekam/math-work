"""Exact palette and phase-free moment check for three pentagons and their center."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
import json


Z=(Q(0),Q(0)); ONE=(Q(1),Q(0)); A=(Q(3),Q(-1)); B=(Q(2),Q(1))


def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x,y):return x[0]-y[0],x[1]-y[1]
def times(x,y):return x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1]
def scale(x,k):return x[0]*k,x[1]*k
def inverse(x):
    conjugate=(x[0]+x[1],-x[1]); norm=times(x,conjugate)
    assert norm[1]==0 and norm[0]!=0
    return scale(conjugate,1/norm[0])
def positive(x):
    # Twice x is (2*x0+x1)+x1*sqrt(5).
    u,v=2*x[0]+x[1],x[1]
    if not v:return u>0
    if not u:return v>0
    if (u>0)==(v>0):return u>0
    return (u>0)==(u*u>5*v*v)
def total(values):
    out=Z
    for x in values:out=plus(out,x)
    return out
def encoded(x):return [str(v) for v in x]


def possible_pair(u,v,T):
    center=plus(u,v); S1=scale(center,5); S2=scale(plus(times(center,center),scale(times(u,v),2)),5)
    choices=set()
    for selected in combinations(sorted(T),4):
        last=minus(S1,total(selected))
        if last in selected or not positive(last):continue
        if len(T)==7 and last not in T:continue
        lengths=frozenset((*selected,last))
        if total(times(x,x) for x in lengths)==S2:choices.add(lengths)
    return choices


def distinct_radii():
    small={ONE,A,B}; ratios={times(x,inverse(y)) for x,y in permutations_without_equal(small)}
    assert len(ratios)==6
    paths=ratios|{times(x,y) for x,y in product(ratios,repeat=2)}
    vals=[z for z in paths if positive(minus(z,ONE))]
    counts=Counter(); records=[]
    for s,t in product(vals,repeat=2):
        if not positive(minus(t,s)):continue
        radii=(ONE,s,t); T={times(q,z) for q in small for z in radii}
        if len(T)>7:continue
        assert len(T)>=6
        options=[len(possible_pair(a,b,T)) for a,b in combinations(radii,2)]
        counts[len(T)]+=1
        records.append({'radii':[encoded(v) for v in radii], 'fixed_lengths':len(T), 'pair_list_counts_12_13_23':options})
    records.sort(key=lambda r:r['radii'])
    return {'all_scale_ratios':sorted(map(encoded,ratios)), 'fixed_palette_counts':dict(counts),
            'viable_after_pair_moments':sum(all(row['pair_list_counts_12_13_23']) for row in records),'records':records}


def permutations_without_equal(values):
    return ((u,v) for u,v in product(values,repeat=2) if u!=v)


def equal_pair():
    # z=e^(i*pi/15); X^4+X^3-4X^2-4X+1 is minimal for X=z+z^-1.
    # The identity z^4 f(z+1/z)=Phi_30(z) is checked in the proof.
    zero=(0,0,0,0);one=(1,0,0,0);X=(0,1,0,0)
    def sub(a,b):return tuple(v-w for v,w in zip(a,b))
    def mul(a,b):
        v=[0]*7
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]+=x*y
        for i in (6,5,4):
            v[i-4]-=v[i];v[i-3]+=4*v[i];v[i-2]+=4*v[i];v[i-1]-=v[i]
        return tuple(v[:4])
    traces=[(2,0,0,0),X]
    for _ in range(29):traces.append(sub(mul(X,traces[-1]),traces[-2]))
    assert traces[30]==traces[0] and traces[15]==(-2,0,0,0)
    chord=lambda i:sub(traces[0],traces[i%30])
    a,b=chord(6),chord(12);cross={chord(5+6*j) for j in range(5)}
    palette={a,b}|cross
    assert len(palette)==7 and one in cross
    valid=[v for v in sorted(palette) if mul(a,v) in palette and mul(b,v) in palette]
    return {'fixed_spectrum_basis':sorted(palette),'third_radius_squares':valid}


if __name__=='__main__':
    print(json.dumps({'distinct_radii':distinct_radii(),'equal_pair':equal_pair()},sort_keys=True,indent=2))
