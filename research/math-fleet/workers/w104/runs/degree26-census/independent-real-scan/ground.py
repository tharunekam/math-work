from collections import Counter
from math import gcd
Q=8192; M=Q-1; P=0x201b
# prime M: any nonidentity nonzero element is primitive if polynomial irreducible
ex=[1]; a=2
while a!=1:
    ex.append(a); a<<=1
    if a&Q:a^=P
    assert len(ex)<=M
assert len(ex)==M and len(set(ex))==M
lg=[-1]*Q
for i,a in enumerate(ex):lg[a]=i
def orb(d):return {d*2**i%M for i in range(13)}
positive=[]; neg=[]
for d in range(1,M):
    if d!=min(orb(d)):continue
    c=Counter(); w={}; bad=None
    for x in range(0,Q,2):
        y=(0 if x==0 else ex[lg[x]*d%M])^ex[lg[x+1]*d%M]
        c[y]+=1;w.setdefault(y,[]).append(x)
        if c[y]==3:bad=w[y];break
    if bad is None:positive.append((d,max(c.values())*2))
    else:neg.append((d,bad))
print('Ground orbit positives:',positive)
print('Ground total',len(positive)+len(neg),'negative',len(neg))
import json
json.dump({'poly':P,'positive':positive,'negative_witnesses':neg},open('ground.json','w'))
