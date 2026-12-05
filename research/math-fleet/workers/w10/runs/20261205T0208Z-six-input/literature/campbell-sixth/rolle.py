"""Exact two-variable sign boxes to certify necessary sheet critical points or poles."""
from pathlib import Path
from math import comb,gcd,lcm
from collections import Counter
import argparse,json,sys
from sympy import ZZ
from sympy.polys.rings import ring
from free_slopes import solve,relation,cap,analyze
from contact import data
from math import prod,isqrt

def bern_u(f):
    # f in Z[u,t]. Values below are Bernstein coefficients in u with common scale.
    du=max(i for (i,j) in f);dt=max(j for (i,j) in f)
    L=lcm(*(comb(du,k) for k in range(du+1)))
    a=[[0]*(dt+1) for k in range(du+1)]
    for (i,j),v in f.items():
        for k in range(i,du+1):a[k][j]+=int(v)*comb(k,i)*(L//comb(du,i))
    return a

def project(five):
    R,u,t=ring('u,t',ZZ);v=[*five,t];e=[R.one]+[R.zero]*6
    G=R.one
    for a in v:
        G*=u+a
        for k in range(6,0,-1):e[k]+=a*e[k-1]
    D=128
    p2=-64*e[1];p1=16*(4*e[2]-e[1]**2);p0=-64*e[3]-(p2*p1).quo_ground(128)
    E=(D**2*e[4]-p1*p1-2*p2*p0).quo_ground(256)
    p=-D*u**3+p2*u*u-p1*u+p0
    # Differentiation here is in u=-s. Both s derivatives acquire minus signs.
    dp=-p.diff(u);dG=-G.diff(u)
    K=p*p-D**2*G
    B=4*G*(p*p+D**2*G-E*dp)**2-D**2*(4*p*G-E*dG)**2
    return [bern_u(z) for z in (K,B)]
def bern_t(row,l,h):
    # sign of polynomial on [l,h] by homogeneous positive orthant:
    # (1+W)^d f((l+hW)/(1+W)) has power coefficients equal to Bernstein values times binomial(d,j).
    d=len(row)-1
    Taylor=[sum(row[i]*comb(i,j)*l**(i-j) for i in range(j,d+1))*(h-l)**j for j in range(d+1)]
    return [sum(Taylor[i]*comb(d-i,k-i) for i in range(k+1)) for k in range(d+1)]
def strict(rows):
    return all(min(v)>0 for v in rows) or all(max(v)<0 for v in rows)
def cover(five,ranges,terminal_width=12):
    flags=project(five)
    counts=Counter();active=[]
    def rec(l,h,need):
        counts['boxes']+=1
        remaining=[]
        for i in need:
            z=flags[i]
            if not strict([bern_t(row,l,h) for row in z]):remaining.append(i)
        if not remaining:
            counts['excluded']+=h-l+1;return
        if h-l<=terminal_width:
            active.append((l,h));return
        # If a necessary polynomial provably crosses zero throughout the box,
        # subdivision in t cannot eliminate it, so preserve the whole interval.
        for i in remaining:
            z=flags[i];lo=bern_t(z[0],l,h);hi=bern_t(z[-1],l,h)
            if (min(lo)>0 and max(hi)<0) or (max(lo)<0 and min(hi)>0):
                active.append((l,h));return
        m=(l+h)//2;rec(l,m,remaining);rec(m+1,h,remaining)
    for l,h in ranges:rec(l,h,[0,1])
    merged=[]
    for l,h in active:
        if merged and merged[-1][1]+1==l:merged[-1][1]=h
        else:merged.append([l,h])
    return merged,dict(counts)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('file');args=ap.parse_args()
    for line in Path(args.file).read_text().splitlines():
        r=json.loads(line);five=r['five'];pre=r['active']
        rr,st=cover(five,pre)
        print(json.dumps(dict(five=five,prior=pre,priorCount=sum(h-l+1 for l,h in pre),rolle=rr,remaining=sum(h-l+1 for l,h in rr),counts=st),separators=(',',':')),flush=True)
if __name__=='__main__':main()
