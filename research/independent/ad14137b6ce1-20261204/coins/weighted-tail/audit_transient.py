"""Independent 80-bit fixed-point propagation after division by the growth rate."""
from fractions import Fraction as Q
from pathlib import Path
import sys,json
from tempfile import TemporaryDirectory
from shutil import copyfile
from subprocess import run
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'joins'))
from check_dual_pressure import candidate,upper_power
raw=json.loads((base/'transient-pressure-receipt.json').read_text())
row=next(r for r in raw['rows'] if r['minimum_width']==1024)
parts=[tuple(Q(x) for x in s['interval']) for s in row['intervals']]
assert len(parts)==14 and parts[0][0]==0 and parts[-1][1]==Q(1,2)
assert all(a[1]==b[0] for a,b in zip(parts,parts[1:]))
S=2**30
P=2**80
def ceil(a,b):return -(-a//b)
total=Q(0)
for lo,hi in parts:
    theta=(lo+hi)/2
    p,d=theta.as_integer_ratio();n=d-p
    # Derive transitions explicitly and use the already certified positive vector.
    v,*_=candidate(theta)
    h=upper_power(6*(hi-lo))
    a=[];b=[];charges=[]
    for i in range(d+1):
        g=min(p,i);a.append(g+n);b.append(max(i-p,0))
        charges.append(upper_power(Q(12*g,d)))
        assert h*(S*v[a[-1]]+charges[-1]*v[b[-1]])*20<=237*S*S*v[i]
    denom=237*S*S
    def endpoints(out):
        for _ in range(1024):
            out=[ceil(20*h*(S*out[A]+t*out[B]),denom) for A,B,t in zip(a,b,charges)]
        return max(Q(x,P*y) for x,y in zip(out,v))
    direct=endpoints([P]*(d+1))*v[-1]
    reflected=endpoints([upper_power(Q(12*i,d))*(P//S) for i in range(d+1)])*v[0]
    total+=Q(h,S)*(direct+reflected)
assert total<24
assert abs(total-Q(row['prefactor']))<Q(1,10**8)
H=328
a=Q(21901,100000);b=Q(260881,100000)
minl=a*Q(14*H,3)+b*(H-1)+1
assert minl>1024
q=Q(1,32)
window=sum(5*Q(1,2)**(5*j//36-25)*(j/(1-q)+36*q/(1-q)**2) for j in range(H,H+36))
def tail(q):return q**H*(H*(1-q)+q)/(1-q)**2
extra=Q(5,2)*tail(Q(1,2))+10*tail(Q(1,8))
d=324
dense=(32*d+480)*(16896*Q(1,2)**(d//6)+16*2**ceil(d,8)*Q(27,32)**d+2*Q(1,2)**(d//8)+2*Q(1,2)**(2*d))
ledger=json.loads((base/'transient-startup-receipt.json').read_text())
assert window+extra+dense==Q(ledger['all_high_stage_sum'])<Q(18,1000)
print('intervals',len(parts),'80-bit certified coefficient',float(total),'minimum unrounded width',float(minl),'room',float(window+extra+dense))
