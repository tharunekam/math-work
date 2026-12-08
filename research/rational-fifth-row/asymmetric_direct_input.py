"""Extract translated five-label integer-gap charts from the exact graph receipts."""
import argparse
import json
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


def charts(paths):
    cases = defaultdict(set)
    for path in paths:
        for line in path.read_text().splitlines():
            parts = line.split()
            if parts[0] != 'rectangle':
                continue
            a,b,c,_,rev = map(int,parts[1:6])
            rr = [F(0),F(c*c-a*a)]
            cc = [F(a*a),F(b*b)]
            if rev:
                rr,cc = cc,rr
            low = min(rr)
            diff = int(max(rr)-low)
            extra = tuple(sorted(F(v)-low for v in parts[6:9]))
            opp = set(v+low for v in cc+[F(v) for v in parts[9:11]])
            assert len(opp)==4 and len(set(extra)|{F(0),F(diff)})==5
            cases[(diff,extra)].update(opp)
    return cases


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('raw',type=Path,nargs='+')
    ap.add_argument('--native',type=Path,required=True)
    ap.add_argument('--json',type=Path,required=True)
    args=ap.parse_args()
    cases=charts(args.raw)
    records=[]; rows=[]
    for (gap,ss),known in sorted(cases.items()):
        assert len(known)==4
        idx=len(records)
        vals=[]
        for x in ss:
            den=isqrt(x.denominator); assert den*den==x.denominator
            vals.extend([str(x.numerator),str(den)])
        rows.append(' '.join([str(idx),str(gap),*vals]))
        records.append([gap,[str(x) for x in ss],sorted(map(str,known))])
    args.native.write_text('\n'.join(rows)+'\n')
    args.json.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print(len(records),'charts,',len({r[0] for r in records}),'distinct gaps')


if __name__=='__main__':
    main()
