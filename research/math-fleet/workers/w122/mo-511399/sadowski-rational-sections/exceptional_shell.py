"""Check each new coefficient vector on a larger box of Sadowski's three generic sections."""
import argparse
import json
from itertools import product
from pathlib import Path
import exceptional as E

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("old",type=int)
    parser.add_argument("radius",type=int)
    parser.add_argument("part",type=int)
    parser.add_argument("parts",type=int)
    parser.add_argument("destination",type=Path)
    args=parser.parse_args()
    assert 0<=args.old<args.radius and 0<=args.part<args.parts
    finished=set()
    if args.destination.exists():
        finished={tuple(json.loads(line)["coefficients"]) for line in args.destination.read_text().splitlines()}
    words=[v for v in product(range(-args.radius,args.radius+1),repeat=3)
           if v>(0,0,0) and max(map(abs,v))>args.old]
    with args.destination.open("a",buffering=1) as dest:
        for i,j,k in words[args.part::args.parts]:
            if all((i,j,k,e) in finished for e in range(4)):continue
            point=E.qadd(E.qadd(E.multiple(0,i),E.multiple(1,j)),E.multiple(2,k))
            for e,T in enumerate(E.torsion):
                indices=(i,j,k,e)
                if indices in finished:continue
                P=E.qadd(point,T)
                assert P is not None
                result={"coefficients":indices,**E.certify(P[0],indices)}
                print(json.dumps(result,separators=(",",":")),file=dest,flush=True)
                if any(not old for _,_,old in result.get("positive",[])):
                    print("NEW POSITIVE",result,flush=True)

if __name__=="__main__": main()
