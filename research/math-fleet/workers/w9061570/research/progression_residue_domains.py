"""Classify integer divisors common to residue subprogressions. Bounds finite indices only."""
import argparse
import csv
import json
import math
from pathlib import Path
from common_divisors import minimal_relation, short_basis

def main():
    args=argparse.ArgumentParser()
    args.add_argument('h',type=int);args.add_argument('output')
    args=args.parse_args();h=args.h
    previous={json.loads(x)[0]for x in Path('covered-families.jsonl').read_text().splitlines()}
    rows=[list(map(int,r.values()))for r in csv.DictReader(open('all-families-100m.csv'))]
    covered=both=reviewed=0
    with Path(args.output).open('w',buffering=1)as out:
        for F,C,l,u in rows:
            if F in previous:continue
            A=10*C;d=F-10
            parts=[]
            for r in range(h):
                x=l+u*r;m=u*h
                b=short_basis(x,m,len(str(A)))
                G=math.gcd(*(minimal_relation(A,*pair) for pair in b))
                assert G%d==0 and math.gcd(G,10*A)==1
                val=G//d
                if val>1:
                    assert (A*pow(10,x,G)+1)%G==0 and pow(10,m,G)==1
                    assert val.bit_length()<=3*(x-1)
                parts.append(val)
            all_covered=all(v>1 for v in parts)
            if all_covered:covered+=1
            both+=sum(v>1 for v in parts);reviewed+=1
            print(json.dumps([F,parts],separators=(',',':')),file=out)
            if reviewed%50==0: print(h,reviewed,both,covered,flush=True)
    print(json.dumps(dict(step=h,checked=reviewed,residue_classes_divisible=both,whole_families=covered)),flush=True)
if __name__=='__main__':main()
