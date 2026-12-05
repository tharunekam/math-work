"""Check a thin binary range independently of the enclosing 4,096-bit certificate."""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import json
from replay_terminal_openssl import FermatBaseTwo

SMALL_HASH="71429558d4e40749e230d48c206a032dee54421355f7b98d8b23b415c2d38657"
LARGE_HASH="16e4f9c53501624b63e19f300e9aba64126bd9fae6ff14115bb4be1524492c31"


def run(base,large,B):
    if not 2048<=B<=4096:raise ValueError("Requested range is outside the enclosing list")
    def rows(path,h):
        raw=path.read_bytes()
        if sha256(raw).hexdigest()!=h:raise ValueError("Unexpected list")
        return [tuple(map(int,l.split())) for l in raw.decode().splitlines()[:-1]]
    expect=[(u,v) for u,v in rows(large,LARGE_HASH) if (53**v<<u)<=1<<B]
    actual=rows(base,SMALL_HASH)
    primes={p for p in range(2,max(B,1000)+1) if all(p%d for d in range(2,isqrt(p)+1))}
    small=prod(p for p in primes if p<=1000)
    f=FermatBaseTwo()
    try:
        v=checked=0;power=1
        while 2*power<=1<<B:
            for u in range(max(1,((1<<2048)//power).bit_length()),((1<<B)//power).bit_length()):
                n=(power<<u)-1
                if v and gcd(u,v)>1 or v==0 and u not in primes:continue
                if gcd(n,small)>1:continue
                checked+=1
                if f.test(n):actual.append((u,v))
            v+=1;power*=53
    finally:f.close()
    actual.sort(key=lambda pair:(pair[1],pair[0]))
    if actual!=expect:raise ValueError("Coordinate mismatch")
    return {"bits":B,"previous_bits":2048,"previous_verified_pairs":1283,
            "new_modular_tests":checked,"pairs":len(actual),
            "coordinates_sha256":sha256(''.join(f'{u} {v}\n' for u,v in actual).encode()).hexdigest()}


if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('base',type=Path);p.add_argument('large',type=Path)
    p.add_argument('bits',type=int);a=p.parse_args();print(json.dumps(run(a.base,a.large,a.bits),indent=2))
