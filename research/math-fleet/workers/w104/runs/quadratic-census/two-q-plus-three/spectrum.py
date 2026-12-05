"""Compute the exact differential spectrum of x^(2Q+3) in time O(m)."""
from collections import Counter
from pathlib import Path
import json

def spectrum(m):
    if m<4:
        raise ValueError("formula in this note assumes m >= 4")
    q=1<<m
    old,kl=-2,1
    for i in range(2,m+1):
        old,kl=kl,-kl-2*old
    eps=(-1)**m
    heavy_split=(q-1-2*eps+kl)//4-1
    split=(q-(2 if m%2 else 4))//6
    if m%2:
        two_heavy=heavy_split//2
        pairs={(4,4):two_heavy,(2,4):2*two_heavy,(2,2):3*(split-two_heavy)}
    else:
        three_heavy=(heavy_split-split)//2
        pairs={(4,4):3*three_heavy,(2,4):2*(split-three_heavy),(2,2):split-three_heavy}
    count=Counter({2:(q//2+1)*(q//2),4:(q//2-1)*(q//4)})
    for (a,b),n in pairs.items():
        overlap=n*(q//(a*b))
        if (a,b)==(2,2) and m%2:
            overlap+=q//2
        count[a]-=overlap
        count[b]-=overlap
        count[a+b]+=overlap
    count[0]=q*q-sum(count.values())
    assert sum(i*v for i,v in count.items())==q*q
    return {i:v for i,v in sorted(count.items()) if v}
if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('check.json').read_text())
    for row in rows:
        assert spectrum(row['m'])=={int(k):n for k,n in row['distribution'].items()}
    print(f"Exact formula matches every differential spectrum coefficient in {len(rows)} complete enumerations")
