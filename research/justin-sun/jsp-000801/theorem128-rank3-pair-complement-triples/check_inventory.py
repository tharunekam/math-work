"""Independent inverse-lift inventory (not enumeration of original short rows)."""
from itertools import product
from math import gcd
from pathlib import Path
from hashlib import sha256
import json

def inventory(a,b,c):
    ans=set()
    for t,u,v,w in product(range(1,12*a+1),range(-3*(a+abs(b)),3*(a+abs(b))+1),range(-3*(a+abs(c)),3*(a+abs(c))+1),range(3*a+1)):
        if gcd(gcd(t,u),gcd(v,w))!=1 or (t+u+v+w)%2: continue
        orbit=[(u,v),(-u,-v)]
        if (a,b,c)==(1,1,-2): orbit += [(-u,v+2*u),(u,-v-2*u)]
        elif b==c: orbit += [(v,u),(-v,-u)]
        if (u,v)!=min(orbit): continue
        for k in range(1,12*a//t+1):
            if k*t%a or k*w%a or k*w>3*a: continue
            if any((k*u+b*x)%a==0 and abs(k*u+b*x)<=3*a and (k*v+c*x)%a==0 and abs(k*v+c*x)<=3*a for x in range(-3,4)):
                ans.add((t,u,v,w));break
    return ans

if __name__=='__main__':
    for family,shape,n,receipt in [(112,(1,1,-2),975,"ap/RECEIPT.json"),(123,(1,2,3),2316,"other/RECEIPT-123.json"),(233,(2,3,3),2501,"other/RECEIPT-233.json")]:
        ans=inventory(*shape)
        data=json.loads(Path(receipt).read_text())
        lines=[]
        for shard in data["shards"]:
            h=shard["hashes"]
            raw=Path(f"cases/{family}-{shard['shard']}.tsv").read_bytes()
            assert sha256(raw).hexdigest()==h["producer.tsv"]
            for name in ("producer.cpp","verifier.cpp","compare.py"):
                assert sha256((Path(receipt).parent/name).read_bytes()).hexdigest()==h[name]
            lines.extend(raw.decode().splitlines())
        keys=[tuple(map(int,l.split()[:4])) for l in lines]
        assert len(keys)==len(set(keys))==n and set(keys)==ans
        assert all('hit=1' not in l for l in lines)
        assert all("degenerate" in l or "covered" in l or "graph=excluded" in l or "hit=0" in l for l in lines)
        print(shape,len(ans),"exact inventory and source/output hashes match")
