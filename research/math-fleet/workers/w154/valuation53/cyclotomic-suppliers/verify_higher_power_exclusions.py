"""Check the 107 possible higher powers below the claimed binary-exponent bound."""
from math import isqrt
from pathlib import Path
from collections import Counter
import json

S = 42_133_553
SHAPES = {"2X-1":(2,1),"4X-3":(4,3),"8X-1":(8,1),"16X-3":(16,3),
          "32X-7":(32,7),"64X-15":(64,15),"128X-31":(128,31)}


def prime(x):
    return x >= 2 and all(x % d for d in range(2,isqrt(x)+1))


def main():
    path=Path(__file__).with_name("higher-power-exclusions.json")
    rows=json.loads(path.read_bytes())
    expected=[]
    for q in range(29,isqrt(S)+1,30):
        if not prime(q):
            continue
        s=q**3
        k=3
        while q*s<S*S:
            if s>=S:
                expected.append((q,k,s))
            s*=q*q
            k+=2
    if [(r["q"],r["k"],int(r["half_exponent"])) for r in rows] != expected:
        raise ValueError("Incomplete or duplicate candidates")
    for r,(_,_,s) in zip(rows,expected):
        d=r["divisor"]
        shape=r["divides"]
        if not 1<d<2*s+1:
            raise ValueError("Divisor is not proper")
        if shape=="2s+1":
            residue=(2*s+1)%d
        elif shape=="2s+3":
            residue=(2*s+3)%d
        else:
            a,b=SHAPES[shape]
            residue=(a*pow(4,s,d)-b)%d
        if residue:
            raise ValueError(r)
    print(json.dumps({"minimum_binary_exponent":2*S*S,"cases":len(rows),
                      "counts_by_k":dict(Counter(k for q,k,s in expected)),
                      "largest_divisor":max(r["divisor"] for r in rows)},indent=2))


if __name__=="__main__":
    main()
