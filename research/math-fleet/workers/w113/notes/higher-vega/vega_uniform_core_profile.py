"""Exact induced-edge profiles of higher Vega graphs with a uniform core."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
import argparse
import json

def core_integer(i,k):
    """Unordered edges on k consecutive vertices of the (3i-1)-vertex core."""
    g=max(0,k-i)
    h=max(0,k-2*i)
    return (g*(g+1)-h*(h+1))//2

def exterior_energy(z):
    return sum(z[j]*(z[(j+1)%6]+z[6+j%2]) for j in range(6))+z[6]*z[7]

def conditional(i,c,z,target):
    core_mass=target-sum(z)
    if not 0<=core_mass<=(3*i-1)*c:
        return None
    if c==0:
        return exterior_energy(z),[0,0,0]
    n,rem=divmod(core_mass,c)
    n=int(n)
    e=c*c*core_integer(i,n)+c*rem*(core_integer(i,n+1)-core_integer(i,n))
    selected=[0,0,0]
    for j in sorted(range(3),key=lambda j:(z[j]+z[j+3],j)):
        selected[j]=min(core_mass,c*(i-int(j==2)))
        core_mass-=selected[j]
        e+=(z[j]+z[j+3])*selected[j]
    return e+exterior_energy(z),selected

def candidate_core_counts(i,c,cap,base,p,target,fast):
    fixed=sum(base)
    if c==0:
        return [0] if fixed<=target<=fixed+cap else []
    n=3*i-1
    lo=max(F(0),(target-fixed-cap)/c)
    hi=min(F(n),(target-fixed)/c)
    if lo>hi:return []
    if not fast:return range(ceil(lo),floor(hi)+1)
    breaks={lo,hi}
    for t in [0,i-1,i,2*i-1,2*i,n]:
        if lo<t<hi:breaks.add(F(t))
    if p<6:
        j=p%3
        for v in range(3):
            if v==j:continue
            # Price on block j equals base[j]+base[j+3]+target-fixed-c*k.
            t=(base[j]+base[j+3]+target-fixed-base[v]-base[v+3])/c
            if lo<t<hi:breaks.add(t)
    def at(k):
        z=base.copy();z[p]=target-fixed-k*c
        return conditional(i,c,z,target)[0]
    points=set()
    ordered=sorted(breaks)
    if len(ordered)==1:
        if lo.denominator==1:points.add(int(lo))
    for low,high in zip(ordered,ordered[1:]):
        l,r=ceil(low),floor(high)
        if l>r:continue
        points.update((l,r))
        if r-l<2:continue
        v0,v1,v2=(at(l+j) for j in range(3))
        curvature=v2-2*v1+v0
        if curvature>0:
            center=F(l)+F(1,2)-(v1-v0)/curvature
            points.update(max(l,min(r,v)) for v in (floor(center),ceil(center)))
    return sorted(points)

def minimum(i,core_capacity,exterior,target=None,fast=True):
    """Return exact energy, eight exterior selections and three core block masses."""
    c=F(core_capacity); w=list(map(F,exterior))
    assert i>=2 and len(w)==8 and min([c]+w)>=0
    total=(3*i-1)*c+sum(w)
    target=total/2 if target is None else F(target)
    assert 0<=target<=total
    best=None
    def update(z):
        nonlocal best
        ans=conditional(i,c,z,target)
        if ans is not None and (best is None or ans[0]<best[0]):
            best=ans[0],tuple(z),tuple(ans[1])
    for mask in range(256):
        z=[v if mask>>j&1 else F(0) for j,v in enumerate(w)]
        update(z)
        for p in range(8):
            if mask>>p&1 or w[p]==0:continue
            for k in candidate_core_counts(i,c,w[p],z,p,target,fast):
                augmented=z.copy();augmented[p]=target-sum(z)-c*k
                assert 0<=augmented[p]<=w[p]
                update(augmented)
    assert best is not None
    return best

def survey(i,mode):
    # Integer arithmetic in doubled vertex masses and fourfold edge units.
    n=3*i+7;odd=n%2
    H=n if mode=="fractional" else n-odd if mode=="floor" else n+odd
    for e in product((0,2),repeat=8):
        yield e,H
    if mode=="fractional" and odd:
        for p in range(8):
            for e in product((0,2),repeat=7):yield e[:p]+(1,)+e[p:],H

def score4(i,e,H):
    k2=H-sum(e)
    if not 0<=k2<=2*(3*i-1):return None
    k,half=divmod(k2,2)
    cost=4*core_integer(i,k)+2*half*(core_integer(i,k+1)-core_integer(i,k))
    for price,cap in sorted((e[j]+e[j+3],2*(i-int(j==2))) for j in range(3)):
        take=min(k2,cap);cost+=price*take;k2-=take
    return cost+exterior_energy(e)

def uniform_formula4(i,mode):
    if i==2:return {"fractional":12,"floor":8,"ceil":16}[mode]
    n=3*i+7
    if n%2==0 or mode=="fractional":return (i*i+23+int(i%2==0))//2
    h=(n//2 if mode=="floor" else (n+1)//2)-4
    return 4*(core_integer(i,h)+3)

def uniform_certificate():
    records={}
    for mode in ("floor","fractional","ceil"):
        small={}
        for i in range(2,11):
            vals=[v for e,H in survey(i,mode) if (v:=score4(i,e,H)) is not None]
            best=min(vals); assert best==uniform_formula4(i,mode)
            small[i]=[best,vals.count(best)]
        rays={}
        # From i=11 the core load lies between its largest block and the
        # sum of its two smallest blocks, for all three requested half sizes.
        for i in (11,12):
            diffs=[]
            for e,H in survey(i,mode):
                d0=score4(i,e,H)-uniform_formula4(i,mode)
                d1=score4(i+2,e,H+6)-uniform_formula4(i+2,mode)
                d2=score4(i+4,e,H+12)-uniform_formula4(i+4,mode)
                assert d0>=0 and d1>=d0 and d2-d1==d1-d0
                diffs.append((d0,d1-d0))
            assert any(x==(0,0) for x in diffs)
            rays[i]={"profiles":len(diffs),"minimum_gap":min(v for v,s in diffs),
                "minimum_two_index_slope":min(s for v,s in diffs),
                "identically_minimizing":sum(x==(0,0) for x in diffs)}
        records[mode]={"small_fourfold_minima_and_profile_counts":small,"parity_rays":rays}
    return records

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--index",type=int);p.add_argument("--core",type=F,default=F(1))
    p.add_argument("--exterior",type=F,nargs=8,default=[F(1)]*8)
    p.add_argument("--mass",type=F);args=p.parse_args()
    if args.index is None: print(json.dumps(uniform_certificate(),sort_keys=True));return
    value,z,core=minimum(args.index,args.core,args.exterior,args.mass)
    print(json.dumps({"unnormalized_energy":str(value),"exterior_selected":list(map(str,z)),
        "core_block_selected_masses":list(map(str,core))}))

if __name__=="__main__":main()
