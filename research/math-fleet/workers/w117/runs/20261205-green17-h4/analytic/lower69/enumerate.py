"""Enumerate exact four-red 69-cell sets, using the singleton intervals forced by 17-term consecutive progressions."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json,hashlib
R=[]
# The first 68 cells split into four 17-runs each needing a red. Thus every 4-red solution has its unique reds there.
P=[(a,d,{a+t*d for t in range(17)}) for d in range(1,5) for a in range(69-16*d)]
for a,b,c,d in product(range(17),repeat=4):
 z=(a,17+b,34+c,51+d);s=set(z)
 if any(2*y==x+t for x,y,t in combinations(z,3)):continue
 if all(s&q for _,_,q in P):R.append(z)
out=Path(__file__).resolve().parent/'four69.txt';out.write_text(''.join(' '.join(map(str,z))+'\n' for z in R))
print('exhaustive-native',len(R),'distinct',len(set(R)),'sha',hashlib.sha256(out.read_bytes()).hexdigest(),'boundaries',[(i,sum(i in z for z in R)) for i in [0,1,16,17,34,51,68]],'first',R[:6])
