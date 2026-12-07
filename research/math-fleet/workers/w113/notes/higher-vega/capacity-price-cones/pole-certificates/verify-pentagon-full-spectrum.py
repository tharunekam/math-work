"""Exhaustive small integer cross-check of the complete C5 physical minimum."""
from fractions import Fraction as F
from math import lcm
import json
n=5
edges=[(i,(i+1)%5) for i in range(5)]
independent=[(i,(i+2)%5) for i in range(5)]
def compositions(total,slots):
    if slots==1:
        yield (total,)
        return
    for x in range(total+1):
        for other in compositions(total-x,slots-1):
            yield (x,*other)
def physical(w):
    # Integer units represent twice an atom's original weight.
    total=sum(w)
    best=None
    for pivot in range(5):
        remaining=[i for i in range(5) if i!=pivot]
        for mask in range(16):
            y=[0]*5
            for j,i in enumerate(remaining):
                if mask>>j&1:y[i]=2*w[i]
            y[pivot]=total-sum(y)
            if 0<=y[pivot]<=2*w[pivot]:
                val=sum(y[i]*y[j] for i,j in edges)
                best=val if best is None else min(best,val)
    assert best is not None
    return best
def formula(w):
    total=sum(w)
    return max(0,min(2*min(w[i],w[j])*(total-2*w[i]-2*w[j]) for i,j in independent)) if all(2*(w[i]+w[j])<total for i,j in independent) else 0
total=positive=0
for mass in range(1,19):
    for w in compositions(mass,5):
        got=physical(w)
        assert got==formula(w),w
        total+=1
        positive+=got>0
levels=0
for j in range(32,64):
    u=F(j,64);D=2*(1+u*u);b=u*(1-u)**2/D**2
    alpha=u/D;low=2*(1-u)**2/D;high=2*u*u/D;other=(1-u)/D
    assert b==alpha*(F(1,2)-2*alpha) and low==1-4*alpha
    assert (F(1,2)-high)**2==F(1,4)-4*alpha*alpha
    for p in [(low,alpha,alpha,alpha,alpha),(high,alpha,other,other,alpha)]:
        assert sum(p)==1
        den=lcm(*(v.denominator for v in p));w=[int(v*den)for v in p]
        assert F(physical(w),4*den*den)==b
    levels+=1
print(json.dumps({'lattice_total_mass_range':[1,18],'labeled_weight_vectors':total,
 'positive_half_minimum_vectors':positive,'rational_full_spectrum_levels':levels,
 'verified_coordinate_equality_profiles':2*levels},indent=2))
