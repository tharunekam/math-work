import json
from itertools import combinations
from math import gcd
from pathlib import Path

packet=json.loads(Path(__file__).with_name('six-certificate.json').read_text())
F=[0,1]
while F[-1]<1600:
    F.append(F[-1]+F[-2])
rows=packet['templates']
for row in rows:
    assert len(row)==6 and len({h for h,s,t in row})==6
    for h,s,t in row:
        assert s>=2 and t>=2 and (F[s]%2 or F[t]%2) and h==F[s]+F[t]**2

def good(n,row):
    values=[n-h for h,s,t in row]
    return all(r>=3 and r%2 for r in values) and all(gcd(u,v)==1 for u,v in combinations(values,2))

assert len(packet['high'])==210
for a,index in enumerate(packet['high']):
    row=rows[index]
    assert good(1260+a,row)
    for (u,_,_),(v,_,_) in combinations(row,2):
        assert 210**7%abs(u-v)==0

assert len(packet['small'])==1260
gaps=[]
for n,index in enumerate(packet['small']):
    if index>=0:
        assert good(n,rows[index])
    else:
        candidates={n-F[s]-F[t]**2 for s in range(2,len(F)) for t in range(2,len(F))
                    if (F[s]%2 or F[t]%2) and n-F[s]-F[t]**2>=3 and (n-F[s]-F[t]**2)%2}
        assert all(any(gcd(a,b)>1 for a,b in combinations(S,2)) for S in combinations(candidates,6))
        gaps.append(n)
assert gaps==list(range(28))+[30,31,32]==packet['failures']
print(json.dumps({'tables':len(rows),'modulus':210,'periodic_classes':210,'finite_checked':1260,
    'last_failure':max(gaps),'earlier_successes':[28,29],'largest_shift':max(h for row in rows for h,s,t in row)}))
