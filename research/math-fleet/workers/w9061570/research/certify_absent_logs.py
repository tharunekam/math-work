"""Construct local subgroup or incompatible-exponent certificates for every absent log."""
import argparse
import csv
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
from sympy import discrete_log, factorint, n_order


@lru_cache(maxsize=None)
def local_order(modulus):
    order=int(n_order(10,modulus))
    assert pow(10,order,modulus)==1
    assert all(pow(10,order//p,modulus)!=1 for p in factorint(order))
    return order


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("prefixes",type=Path)
    ap.add_argument("families",type=Path)
    ap.add_argument("certificates",type=Path)
    args=ap.parse_args()
    positives={int(row["F"]) for row in csv.DictReader(args.families.open())}
    subgroup=conflict=0
    with args.certificates.open("w",newline="") as out:
        cert=csv.writer(out,lineterminator="\n")
        for line in args.prefixes.read_text().splitlines():
            f,c,last=map(int,line.split())
            if f in positives: continue
            d=f-10
            target=(-pow(10*c,-1,d))%d
            mods=[int(p**e) for p,e in factorint(d).items()]
            exponents=[]
            for m in mods:
                order=local_order(m)
                if pow(target,order,m)!=1:
                    cert.writerow((f,"subgroup",m,order));subgroup+=1
                    break
                exponents.append((m,order))
            else:
                residues=[]
                for m,order in exponents:
                    l=int(discrete_log(m,target%m,10)) if order>1 else 0
                    assert pow(10,l,m)==target%m and 0<=l<order
                    residues.append((m,order,l))
                found=False
                for (m1,o1,l1),(m2,o2,l2) in combinations(residues,2):
                    if (l1-l2)%gcd(o1,o2):
                        cert.writerow((f,"incompatible",m1,o1,l1,m2,o2,l2));conflict+=1
                        found=True
                        break
                assert found,(f,target,exponents,residues)
    print(f"subgroup_exclusions={subgroup} incompatible_local_exponents={conflict} total={subgroup+conflict}")


if __name__=="__main__":
    main()
