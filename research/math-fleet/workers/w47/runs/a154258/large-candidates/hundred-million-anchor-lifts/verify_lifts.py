"""Build or verify compact exact-multiplicity and first-witness records for anchor lifts."""
import argparse, csv, gzip, hashlib, json
from collections import Counter
from pathlib import Path
from sympy import isprime

LOW, HIGH, WHEEL = 1200000000000000, 1400000000000000, 6469693230


def fibs():
    f=[0,1]
    while f[-1]<HIGH:
        f.append(f[-1]+f[-2])
    return f


def start(a):
    return LOW+(a-LOW)%WHEEL


def pack(a,path):
    raw=bytearray()
    with path.open() as f:
        for j,row in enumerate(csv.DictReader(f)):
            assert int(row["n"])==start(a)+j*WHEEL
            raw.extend(int(row[k]) for k in ("distinct_primes","s","t"))
    assert len(raw)==3*((HIGH-start(a))//WHEEL+1)
    return gzip.compress(bytes(raw),compresslevel=9,mtime=0)


def verify(a,path):
    archive=path.read_bytes()
    raw=gzip.decompress(archive)
    first=start(a)
    count=(HIGH-first)//WHEEL+1
    assert len(raw)==3*count
    f=fibs()
    shifts=sorted({f[s]+f[t]**2 for s in range(2,len(f)) for t in range(2,len(f))
                   if (f[s]%2 or f[t]%2) and (f[s]+f[t]**2)%2!=a%2 and f[s]+f[t]**2+3<=HIGH})
    hist=Counter(raw[::3])
    min_count=min(hist)
    checked=[]
    for j,(c,s,t) in enumerate(zip(raw[::3],raw[1::3],raw[2::3])):
        n=first+j*WHEEL
        assert c>0 and s>=2 and t>=2 and (f[s]%2 or f[t]%2)
        p=n-f[s]-f[t]**2
        assert p%2 and isprime(p)
        if c==min_count or j in (0,count//4,count//2,3*count//4,count-1):
            primes=[n-u for u in shifts if u+3<=n and isprime(n-u)]
            assert c==len(primes) and primes[0]==p
            checked.append({"n":n,"distinct":c,"primes":primes})
    return {"residue":a,"first":first,"last":first+(count-1)*WHEEL,"inputs":count,
            "minimum":min_count,"histogram":dict(sorted(hist.items())),"sum":sum(k*v for k,v in hist.items()),
            "all_first_primes_checked":count,"complete_independent_recounts":checked,
            "sha256":hashlib.sha256(archive).hexdigest(),
            "first_prime_bytes_format":"gzip of consecutive three-byte (distinct count, first s, first t) records; no file header"}


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("residue",type=int)
    ap.add_argument("archive",type=Path)
    ap.add_argument("--from-csv",type=Path)
    args=ap.parse_args()
    if args.from_csv is not None:
        args.archive.write_bytes(pack(args.residue,args.from_csv))
    print(json.dumps(verify(args.residue,args.archive),indent=2))
