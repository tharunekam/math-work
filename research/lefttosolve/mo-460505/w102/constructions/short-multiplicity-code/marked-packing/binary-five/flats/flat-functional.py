"""Exact, standard-library check of an affine-chart Farkas functional on the binary spread."""
from itertools import combinations
import argparse
import json
from math import gcd
from pathlib import Path

def trans(x,g):
    for i,m in enumerate((0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0xffff)):
        if g & (1<<i):x=((x&m)<<(1<<i))|((x&(~m&0xffffffff))>>(1<<i))
    return x

def syms(lines):
    lines={tuple(sorted(u)) for u in lines}
    for a,b in ((a,b) for a in range(1,4) for b in range(1,4) if a!=b):
        for c in range(4,8):
            for d in range(8,32):
                for e in range(8,32):
                    if d>>3==e>>3:continue
                    perm=[0]
                    for bit in [a,b,c,d,e]:perm+=[v^bit for v in perm]
                    if all(tuple(sorted(perm[v] for v in u)) in lines for u in lines):yield perm

def build(lines):
    perms=list(syms(lines));assert len(perms)==24
    point_orbits=[];line_orbits=[]
    remaining=set(range(1,32))
    while remaining:
        x=min(remaining);orb=sorted({p[x] for p in perms});remaining.difference_update(orb);point_orbits.append(orb)
    remaining={tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,32),2)}
    while remaining:
        t=min(remaining);orb=sorted({tuple(sorted(p[x] for x in t)) for p in perms});remaining.difference_update(orb);line_orbits.append(orb)
    targets=[729,32*243]+[len(o)*32*81 for o in point_orbits]+[len(o)*32*27 for o in line_orbits]
    def column(v):
        move=[trans(v,d) for d in range(32)]
        return [1,v.bit_count()]+[sum((v&move[d]).bit_count() for d in o) for o in point_orbits]+[
            sum((v&move[a]&move[b]).bit_count() for a,b,c in o) for o in line_orbits]
    return targets,column,point_orbits,line_orbits

def discover(rows,targets):
    import numpy as np
    from scipy.optimize import linprog
    # All entries count labelled flags and are nonnegative; rounding multipliers
    # upward preserves a strict pointwise separating inequality after scaling.
    from math import ceil
    A=np.array(rows,dtype=float); rhs=np.array(targets,dtype=float)
    cost=[1]*len(targets)
    for den in (1,2,4,8,16,32,64,100,1000,10000):
        # l1-minimize a separating inequality with a strictly negative expected sum.
        B=np.column_stack((A,-A));lim=linprog(cost+cost,A_ub=np.vstack((-B,np.r_[rhs,-rhs])),
                b_ub=np.r_[np.zeros(len(rows)),-1],method='highs-ds',
                options={'threads':1,'parallel':False})
        if not lim.success:raise ValueError(lim.message)
        v=lim.x[:len(rhs)]-lim.x[len(rhs):]
        scale=den/max(abs(v))
        nums=[ceil(float(w)*scale-1e-9) for w in v]
        slack=min(sum(a*b for a,b in zip(c,nums)) for c in rows)
        if slack<0:nums[0]-=slack
        if sum(a*b for a,b in zip(targets,nums))<0:
            div=gcd(*nums)
            return [n//div for n in nums]
    raise ValueError('no exact certificate generated')

def main():
    p=argparse.ArgumentParser();p.add_argument('spread',type=Path);p.add_argument('masks',type=Path);p.add_argument('--solve',action='store_true')
    a=p.parse_args();class0=json.loads(a.spread.read_bytes())['GL_classes'][0]
    targets,encode,points,lines=build(class0['binary_lines'])
    masks=list(map(int,a.masks.read_text().split()))
    if len(masks)!=5141 or len(set(masks))!=5141:raise ValueError('incomplete class-0 admissible orbit roster')
    rows=sorted({tuple(encode(v)) for v in masks})
    out=Path(__file__).with_name('class-0-functional.json')
    if a.solve:
        weights=discover(rows,targets)
        out.write_text(json.dumps({'weights':weights,'difference_orbits':points,'binary_plane_orbits':lines},indent=1)+'\n')
    fixed=json.loads(out.read_bytes());weights=fixed['weights']
    assert fixed['difference_orbits']==points and fixed['binary_plane_orbits']==[[list(t) for t in o] for o in lines]
    vals=[sum(a*b for a,b in zip(row,weights)) for row in rows];total=sum(a*b for a,b in zip(weights,targets))
    assert len(weights)==len(targets) and min(vals)>=0 and total<0
    print(json.dumps({'subset_orbits':len(masks),'different_moment_columns':len(rows),'moment_rows':len(targets),
        'nonzero_integer_coefficients':sum(bool(n) for n in weights),'coefficient_range':(min(weights),max(weights)),
        'minimum_value_per_hyperplane':min(vals),'necessary_total_over_729':total}))
if __name__=='__main__':main()
