"""Prepare three four-label subproblems retaining both integer anchors of each original chart."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('charts',type=Path)
    p.add_argument('--out',type=Path,required=True)
    o=p.parse_args()
    source=json.loads(o.charts.read_text()); cases={}
    for i,(D,rs,known) in enumerate(source):
        for pair in combinations(sorted(map(F,rs)),2):
            cases.setdefault((D,pair),[]).append(i)
    data=[];wire=[]
    for i,((D,rs),ids) in enumerate(sorted(cases.items())):
        data.append([D,list(map(str,rs)),ids]); labels=[*rs,rs[0]]
        vals=[v for x in labels for v in [x.numerator,isqrt(x.denominator)]]
        assert all(isqrt(x.denominator)**2==x.denominator for x in labels)
        wire.append(' '.join(map(str,[i,D,*vals])))
    Path(str(o.out)+'.in').write_text('\n'.join(wire)+'\n')
    Path(str(o.out)+'.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(len(data),'distinct four-label subcharts from',len(source))


if __name__=='__main__':main()
