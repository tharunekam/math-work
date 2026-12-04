"""Exact two-column rank-one seed recovery at torsion-adjacent parameters."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global'))
from fixed_t_heights import add,height,root3_coordinates,primitive_certificates

def points(a,b,indices):
    d=a**3-b**3
    G=(F(12*d,a-b),F(36*d*(a+b),a-b))
    table={1:G}
    out={}
    for i in range(2,max(map(abs,indices))+1):
        table[i]=add(table[i-1],G)
    for j in indices:
        dX,dY=table[abs(j)]
        U,V=root3_coordinates((dX,dY if j>0 else -dY),d)
        out[j]=(U,-V)
    return out

def rows(a,b,k,n,m):
    pts=points(a,b,(k,n,m))
    lower=pts[k][1]
    if lower<=0:return None
    grid=[(pts[i][1]/lower,pts[i][0]/lower) for i in (k,n,m)]
    r=grid[0][1]
    if min(x for x,y in grid[1:])<=1 or any(y<=x for x,y in grid):return None
    if len(set(sum(map(list,grid),[])))<6:return None
    if any(height(x)>height(r) for x,y in grid[1:]):return None
    assert all(y**3-x**3==r**3-1 for x,y in grid)
    return grid

if __name__=='__main__':
    for k,n,m,lo,hi in [(-8,1,2,F(1),F(126,100)),(9,1,-3,F(11,5),F(12,5))]:
        count=0
        for a in range(2,380):
            for b in range(1,a):
                if not lo<F(a,b)<hi or gcd(a,b)>1:continue
                grid=rows(a,b,k,n,m)
                if grid:
                    print('indices',k,n,m,'a,b',a,b,'grid (approx.)',[[round(float(t),6) for t in pair] for pair in grid],'axis height bits',[height(grid[0][1]).bit_length()]+[height(x).bit_length() for x,y in grid[1:]],flush=True)
                    count+=1
                    if count>=8:break
            if count>=8:break
        print('total displayed',count,flush=True)
