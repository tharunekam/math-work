from pathlib import Path
from math import isqrt,prod
from hashlib import sha256
import json
p=Path(__file__).resolve().parent
def ints(path):
    data=path.read_bytes()
    pos=0
    while pos<len(data):
        value=0; shift=0
        while True:
            assert pos<len(data)
            c=data[pos];pos+=1
            value+=(c%128)<<shift
            if c<128:break
            shift+=7
        yield value
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
values=[n for n in range(2,1001) if prime(n)]
small=len(values)
it=ints(p/'tail-lucas-rows.bin')
for a in it:
    f=next(it); pairs=[(next(it),next(it)) for _ in range(f)];assert f>0
    assert all(z>0 and i<len(values) for i,z in pairs) and len({i for i,z in pairs})==f
    q=1+prod(values[i]**z for i,z in pairs)
    assert q>values[-1] and pow(a,q-1,q)==1 and all(pow(a,(q-1)//values[i],q)!=1 for i,z in pairs)
    values.append(q)
assert len(values)-small==7397
rows=[];i=0;it=ints(p/'tail-exceptions.bin')
for delta in it:
    i+=delta;z=next(it);q=values[next(it)];m=2*i+1
    assert prime(z) and 1501<z and m<=5000001 and m+2*q==z**3
    rows.append((m,z,q))
source=[tuple(map(int,line.split())) for line in (p/'sparse-tail.tsv').read_text().splitlines()[1:]]
assert rows==[row for row in source if row[1]>1501]
check={'lucas_rows':len(values)-small,'exceptions':len(rows),'verified_all_modular_identities':True,'exact_witness_triplets_match':True,'ordered_prime_table_size':len(values),'hex_sha256':sha256((p/'tail-source.hex').read_bytes()).hexdigest()}
(p/'tail-replay.json').write_text(json.dumps(check,indent=2)+'\n');print(check)
