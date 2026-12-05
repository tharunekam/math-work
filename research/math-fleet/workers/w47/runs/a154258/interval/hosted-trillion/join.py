"""Verify disjoint or contiguous hosted parity sweeps from the saved solver stdout."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import json

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("lower",type=int)
    p.add_argument("upper",type=int)
    p.add_argument("logs",nargs="+",type=Path)
    args=p.parse_args()
    sets=defaultdict(dict)
    for path in args.logs:
        for line in path.read_text().splitlines():
            fields=dict(pair.split("=",1) for pair in line.split())
            parity=fields.pop("parity")
            assert parity in ("odd","even")
            vals={k:int(v) for k,v in fields.items()}
            a,b=vals["low"],vals["high"]
            cnt=vals[parity+"_count"]
            assert a<=b and vals["uncovered"]==0
            assert cnt==(b+int(parity=="odd"))//2-((a-1)+int(parity=="odd"))//2
            assert cnt==vals["small_shift_hits"]+vals["large_shift_hits"]
            assert (a,b) not in sets[parity]
            sets[parity][a,b]=cnt
    assert set(sets)=={"even","odd"} and sets["even"].keys()==sets["odd"].keys()
    ordered=sorted(sets["odd"])
    assert ordered[0][0]==args.lower and ordered[-1][1]==args.upper
    assert all(x[1]+1==y[0] for x,y in zip(ordered,ordered[1:]))
    totals={parity:sum(s.values()) for parity,s in sets.items()}
    assert sum(totals.values())==args.upper-args.lower+1
    print(json.dumps(dict(lower=args.lower,upper=args.upper,parity_totals=totals,
                          subintervals=len(ordered),uncovered=0)))
if __name__=="__main__":main()
