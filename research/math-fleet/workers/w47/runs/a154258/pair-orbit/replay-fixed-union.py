from fractions import Fraction
from math import gcd,lcm
import numpy as np
core=[3,5,7,11,13,17,19,23,29,31,41,47,53,61,71,83,107,109,127,167,181,211,223,241,271,281,379,383,421,449,503,541,631,641,769,811,863,911,1009,1087,1103,1427]
cut=[101,151,401,601,701,1051,1201]
def cycle(p):
    a,b=0,1;v=[]
    while not v or (a,b)!=(0,1):
        v.append(a);a,b=b,(a+b)%p
    return np.array(v,dtype=np.int64)
L=lcm(6,*(len(cycle(p)) for p in core)); cells=[(s,t) for s in range(6) for t in range(6) if (s%3!=0)^(t%3!=0)]; costs={c:Fraction(0) for c in cells}
for p in cut:
    v=cycle(p);T=len(v);g=gcd(T,L);d=T//g;h=gcd(g,6);i=np.arange(T,dtype=np.int64)
    keys=(((i[:,None]%g)*g+i[None,:]%g)*p+(v[:,None]+v[None,:]**2)%p).ravel();keys.sort();bounds=np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1,len(keys)]; codes=keys[bounds[:-1]]//p; m=np.zeros(h*h,dtype=np.int64);np.maximum.at(m,((codes//g)%h)*h+(codes%g)%h,np.diff(bounds))
    for s,t in cells:costs[s,t]+=Fraction(int(m[(s%h)*h+t%h]),d*d)
print({str(c):str(v) for c,v in costs.items()})
assert max(v for c,v in costs.items() if c not in [(2,0),(4,0)])==Fraction(23,25)
print('retained 14 cells; worst cost 23/25')
