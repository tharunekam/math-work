"""Deduplicate torsion pairs and record independent 2-descent classes of seed points."""
from math import gcd,isqrt
from fractions import Fraction
from pathlib import Path
import sys,json
p=Path(__file__).resolve().parent
source=Path(sys.argv[1]);dest=Path(sys.argv[2])
maxn=2*int(sys.argv[3]);spf=list(range(maxn+1))
for x in range(2,isqrt(maxn)+1):
 if spf[x]==x:
    for n in range(x*x,maxn+1,x):
        if spf[n]==n:spf[n]=x
idx={x:i+1 for i,x in enumerate(n for n in range(2,maxn+1) if spf[n]==n)}
shift=len(idx)+1
sq=[0]*(maxn+1)
for i in range(2,maxn+1):sq[i]=sq[i//spf[i]]^(1<<idx[spf[i]])
def pair(x,y):return x|(y<<shift)
def insert(piv,v):
 while v:
    d=v.bit_length()-1
    if d not in piv:piv[d]=v;return True
    v^=piv[d]
 return False
stats={};total=0;numgroups=0
with dest.open('w') as out:
 for line in source.read_text().splitlines():
    q,nc,ns,*vals=map(int,line.split());charts=list(zip(vals[0:2*nc:2],vals[1:2*nc:2]));rs=list(zip(vals[2*nc::2],vals[2*nc+1::2]))
    m,n=charts[0];area=sq[m]^sq[n]^sq[n-m]^sq[n+m]
    tor={};insert(tor,pair(area^1,1));insert(tor,pair(sq[2],area))
    distinct={}
    for m,n in rs:
        L=m*n*(n*n-m*m);assert L%q==0 and isqrt(L//q)**2==L//q
        a,b=n+m,n-m;g=gcd(a,b);a//=g;b//=g
        key=min((n,m),(a,b));distinct.setdefault(key,(m,n))
    points=sorted(distinct.values(),key=lambda mn:(mn[1],mn[0]));basis=[];dep=[]
    for m,n in points:
        sig=pair(area^sq[n-m]^sq[m],area^sq[n]^sq[m])
        if insert(tor,sig):basis.append((m,n))
        else:dep.append((m,n))
    stats[len(basis)]=stats.get(len(basis),0)+1;total+=len(points);numgroups+=1
    out.write(' '.join(map(str,[q,nc,len(points),len(basis)]+[x for pair0 in charts+basis+dep for x in pair0]))+'\n')
print('groups',numgroups,'torsion-orbits',total,'lower-bound-ranks',stats)
