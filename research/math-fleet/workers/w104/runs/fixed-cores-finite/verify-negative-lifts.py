"""Independently check six-input fibres and transport them through finite subfields."""
from collections import Counter,defaultdict
import gzip,hashlib,json
from math import gcd
from pathlib import Path
import sys
from verify import check_mod,named,power

def verify(path,limit):
    rows=defaultdict(dict)
    raw=gzip.decompress(path.read_bytes())
    for line in raw.decode('ascii').splitlines():
        k,s,low,b,*points,trial=line.split()
        k,s,low=int(k),int(s),int(low)
        assert 3<=k and 5<=s<=limit and s%2 and s%3
        assert k not in rows[s]
        p=check_mod(k,low);modulus=(1<<k)-1
        d=(-s)%modulus
        assert gcd(d,modulus)==1
        b=int(b,16);xs=[int(x,16) for x in points]
        assert 0<=b<=modulus and len(set(xs))==len(xs)==6
        assert all(0<=x<=modulus for x in xs)
        assert all(power(x,d,p)^power(x^1,d,p)==b for x in xs)
        rows[s][k]=False
    counts=Counter();exceptions=[];degrees=Counter()
    for s in range(5,limit+1,2):
        if s%3==0:continue
        t=2*s-2
        n=12
        while (1<<(n//2))<2*t*t*(2*t-3)+23:
            m=(1<<n)-1
            if gcd(s,m)!=1:
                counts['nonunit']+=1
            elif (label:=named(n,(-s)%m)):
                counts['classical']+=1;exceptions.append([n,s,label])
            else:
                k=next((k for k in sorted(rows[s]) if n%k==0),None)
                assert k is not None,(n,s)
                rows[s][k]=True
                counts['proper_subfield' if k<n else 'ambient_witness']+=1
                degrees[k]+=1
            n+=2
    assert all(used for records in rows.values() for used in records.values())
    return dict(verified=True,odd_core_limit=limit,finite_pairs=sum(counts.values()),
                counts=dict(counts),classical=exceptions,unique_witnesses=sum(map(len,rows.values())),
                witness_degree_uses=dict(sorted(degrees.items())),uncompressed_sha256=hashlib.sha256(raw).hexdigest())
if __name__=='__main__':print(json.dumps(verify(Path(sys.argv[1]),int(sys.argv[2])),indent=2))
