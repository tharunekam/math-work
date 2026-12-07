"""Arithmetic sheet budgets for original nontriangular unit support up to 62."""
from functools import cache
from math import isqrt
import json
from pathlib import Path


def chart_boundary(m):
    square=8*m-4
    return 2+isqrt(square)+(isqrt(square)**2!=square)


@cache
def paid(m,k,matching=None):
    if m==1:
        return 5
    matching=matching if matching is not None else (2 if k==2 else 3)
    possible=[]
    for w in range(m%2,m+1,2):
        if 2*w<m-k*k+(m%2):
            continue
        lower_both=max(m%2,2*w-m)
        upper_outside=2*w-lower_both
        rectangle=2*matching*k-2*(k*k-m+upper_outside)-upper_outside
        possible.append(w+max(chart_boundary(m),rectangle))
    return min(possible)


def partitions(total,minimum=1):
    if total==0:
        yield ()
        return
    for m in range(minimum,total+1):
        for tail in partitions(total-m,m):
            yield (m,)+tail


def main():
    records=[]
    deficient=[]
    for H in range(1,32):
        small=10**6
        for parts in partitions(H):
            k=2*sum(m!=1 for m in parts)
            value=sum(paid(m,k) for m in parts)
            small=min(small,value)
            if value<H:
                deficient.append((H,parts,value))
        records.append([H,small])
    assert deficient==[(30,(2,2,26),29),(30,(2,28),29),(30,(6,24),29),
                       (31,(2,2,27),30),(31,(6,25),30)]
    exceptional={}
    for m in [24,25]:
        lower=min(paid(6,4,4)+paid(m,4,3),paid(6,4,3)+paid(m,4,4))
        assert lower>=m+6
        exceptional[(6,m)]=lower
    for m in [26,27]:
        lower=min(12+paid(m,6,4),14+paid(m,6,3))
        assert lower>=m+4
        exceptional[(2,2,m)]=lower
    exceptional[(2,28)]=min(8+paid(28,4),6+chart_boundary(28)+8)
    assert exceptional[(2,28)]>=30
    output={'half_populations_and_basic_minima':records,
            'exceptional':[[list(parts),v,exceptional[parts]] for _,parts,v in deficient]}
    expected=Path(__file__).with_name('unit-sheet-terminal-62-results.json')
    assert output==json.loads(expected.read_text())
    print(json.dumps(output,separators=(',',':')))


if __name__=='__main__':
    main()
