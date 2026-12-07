"""Integer-only scale iteration and direct finite overlap verification."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json,sys

profile=json.loads(Path(sys.argv[1]).read_text())
g=10**6
s=10**12
f=Fraction(1000001,1000000)
rlo,rhi=Fraction(99999999,100000000),Fraction(100000001,100000000)
beta=Fraction(1,8);ratio=rhi/rlo
osc=ratio*beta/(1-ratio*(1-beta))
assert osc/rlo<=f*f and osc*rhi<=f*f
cells=[profile['values'][i:i+16] for i in range(0,4096,16)]
hi=[max(c)+480 for c in cells]; lo=[min(c)-480 for c in cells]
line=[[10**9*a*b*max(abs(i-j)-1,0)//(g*g*256**2) for j,b in enumerate(lo)] for i,a in enumerate(lo)]
tab=[[sum(map(min,a,b)) for b in line] for a in line]
worst_common=10**9;min_slack=Fraction(1);site_pairs=0
assert max(map(max,tab))<=10**9 and min(hi)>=g
# Precompute the public geometry evaluated at lower ends of closed amplitude cells.
# Integer bin units 1/256000 and raw coarse products in millionths squared.
coarse=[max(hi[i]*hi[i+d] for i in range(256-d)) for d in range(256)]
public=[max(coarse[d]*min(256000,1000*(d+1)+256*k) for d in range(256)) for k in range(1000)]
entry_gap=10**9
for n in range(51,58):
    w=[2*s]*n
    for _ in range(90):
        mass=sum(w); first=sum(i*v for i,v in enumerate(w)); prefix=0;new=[]
        for i in range(n):
            new.append(isqrt(n*n*w[i]*s*s//first))
            prefix+=w[i];first+=2*prefix-mass
        w=new
    den=n*n*s*s
    rows=[[a*b*abs(j-i) for j,b in enumerate(w)] for i,a in enumerate(w)]
    assert all(rlo<=Fraction(sum(row),den)<=rhi for row in rows)
    pos=[]
    for i,v in enumerate(w):
        quotient,rem=divmod(256*(2*i+1),2*n)
        choices=(quotient,) if rem else (quotient-1,quotient)
        cell=max(choices,key=lambda u:hi[u])
        pos.append(cell)
        slack=Fraction(hi[cell],g)-Fraction(v,s)*f*Fraction(9999,10000)
        assert slack>=-Fraction(1,1000);min_slack=min(slack,min_slack)
    assert sum(v*v for v in w)*f*f<=Fraction(365,100)*n*s*s
    assert all(n*max(f*a-b/f,f*b-a/f)<=Fraction(414,100)*s for a,b in zip(w,w[1:]))
    for i,a in enumerate(rows):
        for j,b in enumerate(rows[:i+1]):
            common=sum(map(min,a,b))
            assert common*8>=rhi*den and Fraction(common,den)/(f*f)>=Fraction(38,100)
            gap=int(Fraction(10**9*common,den)/(f*f))-tab[pos[i]][pos[j]]
            assert gap>=2000000;worst_common=min(gap,worst_common);site_pairs+=1
    bands=[max(w[i]*w[i+d] for i in range(n-d)) for d in range(1,n)]
    for k,coarse_value in enumerate(public):
        actual=max(prod*min(1000*(n-1),1000*d+(k+1)*n) for d,prod in enumerate(bands,1))
        actual_upper=Fraction(actual,n*1000*s*s)*f*f
        declared_lower=Fraction(coarse_value,256000*g*g)*Fraction(1000000,999800)
        surplus=(declared_lower-actual_upper)*10**9
        assert surplus>24000000
        entry_gap=min(entry_gap,surplus.numerator//surplus.denominator)
print(json.dumps({'orders':[51,57],'closed_pairs':site_pairs,'minimum_overlap_surplus_billionths':worst_common,'minimum_cell_upper_surplus':str(min_slack),'minimum_entry_surplus_billionths':entry_gap},sort_keys=True,indent=2))
