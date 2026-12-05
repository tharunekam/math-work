"""Scan the basic guarded Bose candidates for uniquely forced incompatible vector hosts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import ctypes as C,json
r=Path(__file__).parent;data=json.loads((r/'rigid-bose-screen.json').read_text());lib=C.CDLL('/tmp/check-partial-hulls-enhanced.so')
lib.check_host_forcing.argtypes=[C.POINTER(C.c_short),C.POINTER(C.c_int),C.POINTER(C.c_int)]
def id(v):return sum(x*3**k for k,x in enumerate(reversed(v)))
out=[];hist=Counter()
for i,case in enumerate(data['survivors']):
    K=case['rows'];p=case['phases'];D=(C.c_short*2187)(*([-1]*2187));D[1]=D[2]=0
    for a,b,c in case['specification']:
        t=K[a]+[p[a]],K[b]+[p[b]],K[c]+[(p[c]+1)%3];v=id(tuple(sum(x)%3 for x in zip(*t)))
        for x in t:
            for y in t:
                if x!=y:D[id(tuple((u-w)%3 for u,w in zip(x,y)))]=v
    w=(C.c_int*4)();n=C.c_int();status=lib.check_host_forcing(D,w,C.byref(n));hist[status]+=1
    out.append({'initial_survivor_index':i,'factorization':case['factorization'],'infinity':case['infinity'],'type':case['type'],'trial':case['trial'],'status':status,'witness':list(w),'hosts_determined_before_exit':n.value})
    if i%20==0:print(i,dict(hist),flush=True)
(r/'forced-host-scan.json').write_text(json.dumps({'outcomes':dict(hist),'trials':out},indent=2)+'\n');print('complete',dict(hist),flush=True)
