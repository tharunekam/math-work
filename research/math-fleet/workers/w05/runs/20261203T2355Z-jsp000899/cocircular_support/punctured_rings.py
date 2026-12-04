"""Exact old-chord intersections for arbitrary large subsets of a regular polygon.
An off-circle noncentral point must be on some symmetry axis if it sees fewer
pinned distances than seed points. Two distinct old hits then determine its
signed radius inside Q(zeta_(2m)). Keep every radius with enough feasible seeds.
"""
from collections import Counter
from itertools import combinations,permutations
import argparse
import json
import sympy as sy


def express(u):return [str(q) for q in u.to_list()]


def circles(m,target,minseed):
    K=sy.QQ.cyclotomic_field(2*m);z=K.unit;one=K.one
    powers=[one]
    for _ in range(1,2*m):powers.append(powers[-1]*z)
    co=lambda k:powers[k%(2*m)]+powers[-k%(2*m)]
    old=[2*one-co(2*j) for j in range(1,m//2+1)];D=set(old);spare=target-len(old)
    assert (minseed+1)//2-spare>=2 and minseed>target and spare>=0
    rows=[]
    # Symmetry axes make angles j*pi/m. They form gcd(2,m) rotation classes as lines.
    for axis in range(1+(m%2==0)):
        proj=[co(2*j-axis) for j in range(m)];values=list(dict.fromkeys(proj));sources={}
        for a,b in combinations(values,2):
            v=a-b;winv=one/v;v2=v*v
            for i,j in permutations(range(len(old)),2):
                # r^2-a*r+1=d_i, r^2-b*r+1=d_j imply r=(d_j-d_i)/(a-b).
                u=old[j]-old[i]
                if u*u-a*u*v+(one-old[i])*v2!=K.zero:continue
                r=u*winv
                if r in (one,-one,K.zero):continue
                sources.setdefault(r,[]).append([i+1,j+1])
        surviving=[];geometry=[]
        for r in sources:
            pinned=Counter(r*r+one-c*r for c in proj)
            nold=sum(n for d,n in pinned.items() if d in D)
            new=sorted((n for d,n in pinned.items() if d not in D),reverse=True)
            maxseed=nold+sum(new[:spare]);
            if maxseed<minseed:continue
            q,qbar=r*powers[axis],r*powers[-axis%(2*m)]
            def seed(j):return powers[2*j%(2*m)]
            lines=[(i,j) for i,j in combinations(range(m),2) if (q-seed(i))*(seed(-j)-seed(-i))==(qbar-seed(-i))*(seed(j)-seed(i))]
            spokes=[r*r+one-c*r for c in proj];good=[]
            for subset in combinations(range(m),minseed):
                idx=set(subset)
                if any(i in idx and j in idx for i,j in lines):continue
                if len(D|{spokes[j] for j in idx})<=target:good.append(subset)
            detail={'signed_radius':express(r),'old_seed_sites':nold,'max_seed_sites_before_lines':maxseed,'seed_pair_lines':lines,'compatible_selections':len(good)}
            geometry.append(detail)
            if good:surviving.append(detail)

        rows.append({'axis_index':axis,'projection_classes':len(values),'two_old_hit_radii_offcircle':len(sources),'after_spoke_count':geometry,'compatible':surviving})
    return {'ring_order':m,'required_cocircular_sites':minseed,'old_values':len(D),'fresh_slots':spare,'axes':rows}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--minseed',type=int,default=11);p.add_argument('--target',type=int,default=7);p.add_argument('--orders',type=int,nargs='+',default=list(range(11,16)));a=p.parse_args();print(json.dumps([circles(m,a.target,a.minseed) for m in a.orders],indent=2))
