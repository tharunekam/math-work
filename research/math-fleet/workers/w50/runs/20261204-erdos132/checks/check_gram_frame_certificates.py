"""Check every Gram residual and certify every basis determinant at all real roots."""
import argparse
import json
from fractions import Fraction
from math import gcd
from pathlib import Path
from anchor_heron_bezout import inverse, minus, polynomial, scale, times


def primitive(values):
    coeffs = list(map(int, values))
    d = 0
    for c in coeffs:
        d = gcd(d, c)
    if not d:
        raise ValueError("zero purported basis determinant")
    if coeffs[-1] < 0:
        d = -d
    return tuple(str(c//d) for c in coeffs), d


def produce(source, dest):
    orbits=json.loads((source/"gram-orbits.json").read_text())
    congruences=json.loads((source/"gram-identities.json").read_text())
    for row in congruences:
        f,p,q=map(polynomial,(row["F"],row["P"],row["Q"]))
        s=Fraction(row["multiplier"])
        if s<=0 or minus(scale(p,s),times(f,q)):
            raise ValueError("invalid residual identity")
    used=set()
    table={}
    frames=[]
    total=0
    for row in orbits:
        n=row["n"]
        if len(row["entries"]) != n*(n+1)//2:
            raise ValueError("incomplete Gram matrix")
        total += len(row["entries"])
        used.update(x for x in row["entries"] if x>=0)
        h,factor=primitive(row["basisDeterminant"])
        f=tuple(row["basisModulus"])
        if any(str(factor*int(c))!=org for c,org in zip(h,row["basisDeterminant"])):
            raise ValueError("basis normalization failure")
        if (f,h) not in table:
            u,v=inverse(polynomial(list(h)),polynomial(list(f)))
            table[f,h]=len(table),dict(F=f,H=h,U=list(map(str,u)),V=list(map(str,v)))
        frames.append([row["n"],row["pattern"],row["orbit"],table[f,h][0],str(factor)])
    if total!=33745 or len(table)!=65 or sorted(used)!=list(range(379)):
        raise ValueError("wrong coverage")
    result=dict(frames=[r for _,r in table.values()],orbit_frames=frames)
    dest.write_text(json.dumps(result,separators=(",",":"))+"\n")
    print(f"Verified {len(congruences)} residual and {len(table)} basis certificates for {total} matrix entries")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    produce(args.source,args.output)
