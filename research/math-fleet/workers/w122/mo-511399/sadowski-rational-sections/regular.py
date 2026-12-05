from pell_surface import *
from itertools import product
from pathlib import Path
import json
S,R,L=P[:3]
classes={-K.one:'-1',K.zero:'0',t:'t',4*t+1:'4t+1',
         (21*t+13+3*s)/2:'(21t+13+3s)/2',(21*t+13-3*s)/2:'(21t+13-3s)/2',
         (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24):'Sadowski quintic'}
def regular(x):
    if not x:return True
    if x.numer.degree()>x.denom.degree():return False
    d=x.denom
    while d.degree()>0:
        d,r=divmod(d,g.numer)
        if r:return False
    return True
def key(i,j,k):return 3*i*i+5*j*j+6*k*k-2*i*j-2*i*k-4*j*k
report=[];tested=0;poss=[]
def write():
    Path(__file__).with_name('regular.json').write_text(json.dumps(dict(tested=tested,coefficient_triples=poss,regular=report),indent=2)+'\n')
for i,j,k in product(range(-3,4),range(-2,3),range(-2,3)):
    if (i,j,k)<(0,0,0):continue
    if key(i,j,k)>2*(16 if (k==0 and j==2*i) else 8):continue
    poss.append([i,j,k])
    u=add(add(mul(S,i),mul(R,j)),mul(L,k))
    for n,tor in enumerate(T):
        v=add(u,tor);tested+=1
        if v is None:continue
        x=v[0]
        if regular(x):
            report.append(dict(coefficients=[i,j,k],torsion=n,mark=classes.get(x,str(x))))
    write()
print(json.dumps(dict(tested=tested,triples=len(poss),results=report),indent=2))
