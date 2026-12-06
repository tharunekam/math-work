import json
import sys
from pathlib import Path
from math import gcd

sys.set_int_max_str_digits(0)
root=Path(sys.argv[1])
data=Path(__file__).resolve().parent
base=json.loads((data/"summary.json").read_text())
summary=[]
for expected in base["parities"]:
    parity=expected["parity"]
    F=[0,1]
    for i in range(2,481):
        F.append(F[-1]+F[-2])
    V=sorted({F[s]+F[t]**2 for s in range(2,481) for t in range(2,245)
       if (F[s]%2 or F[t]%2) and (F[s]+F[t]**2)%2!=parity})
    support=int(expected["support"])
    assert len(V)==expected["rows"] and str(V[-1])==expected["largest_shift"]
    types={}
    total_pairs=total_positive=0
    for shard in range(16):
        path=root/f"w12-collision-480-244-{parity}-{shard}"/"types.json"
        r=json.loads(path.read_text())
        assert (r["shard"],r["shards"],r["smax"],r["tmax"],r["parity"],r["rows"])==(shard,16,480,244,parity,len(V))
        assert r["pairs"]==sum(range(shard,len(V),16))
        assert len(r["types"])==len({v[0] for v in r["types"]})
        assert sum(v[1] for v in r["types"])==r["positive"]
        for value,count,i,j in r["types"]:
            assert 0<=i<j<len(V) and j%16==shard and count>0
            assert gcd(V[j]-V[i],support)==int(value)>1
            if value in types:
                types[value]["count"]+=count
            else:
                types[value]={"count":count,"witness":[i,j]}
        total_pairs+=r["pairs"];total_positive+=r["positive"]
    assert total_pairs==len(V)*(len(V)-1)//2==expected["pairs"]
    summary.append({"parity":parity,"rows":len(V),"pairs":total_pairs,"positive":total_positive,"types":types})
print(json.dumps(summary,separators=(",",":")))
