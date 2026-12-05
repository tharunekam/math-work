"""Verify the seed-(4,27) fifth-section separation by checking index classes one at a time."""
from pathlib import Path
import json
import numpy as np

root=Path(__file__).resolve().parent
base=json.loads((root.parent/'sadowski-index'/'seed-4.json').read_text())
K=base['common_period']
B=10000
delta=np.arange(-B,B+1,dtype=np.int64)
data=[]
for p,period,_ in base['primes_and_prefix_survivor_counts']:
    tr=[4,9932]
    for j in range(2,period+2):tr.append((2114*tr[j-1]-tr[j-2]+1472)%p)
    assert tr[period]%p==4%p and tr[period+1]%p==9932%p
    qr={j*j%p for j in range(p)}
    state=[]
    for t in tr[:period]:
        b,c=12*t+7,12*t*t+19*t+8
        center=(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)
        mask=np.array([((d+center+1)*(b*(center+d)+1)*(c*(center+d)+1))%p in qr for d in range(p)])
        assert mask[0]
        state.append(mask)
    data.append((p,state))
for k in range(K):
    d=delta
    for p,state in data:
        d=d[state[k%len(state)][d%p]]
        if len(d)==1:break
    assert len(d)==1 and d[0]==0
print('For each of 2520 index classes only offset 0 survived among -10000 through 10000.')
