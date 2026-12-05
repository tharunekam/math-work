"""Hadamard-derived complete 2-(13,6,5) supports with a distinguished pair of rows and column."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

def derive(rows,a,b,c):
    assert 0<=c<28
    side=bool((rows[a]^rows[b]) >> c & 1)
    columns=[i for i in range(28) if bool((rows[a]^rows[b]) >> i & 1)==side and i!=c]
    assert len(columns)==13
    blocks=[]
    for r,H in enumerate(rows):
        if r==a or r==b:continue
        norm=H^rows[a]; sign=norm>>c&1
        mask=sum(1<<j for j,i in enumerate(columns) if norm>>i&1==sign)
        assert mask.bit_count()==6
        blocks.append(mask)
    assert all(sum(v>>i&v>>j&1 for v in blocks)==5 for i,j in combinations(range(13),2))
    return blocks

def main():
    mats=[[int(x,16) for x in row.split()] for row in Path(__file__).with_name('had28.txt').read_text().splitlines()]
    hist=Counter(); profiles=Counter()
    for M in mats:
        assert len(M)==28 and all((a^b).bit_count()==14 for a,b in combinations(M,2))
        B=derive(M,0,1,0)
        num=Counter((a&b).bit_count() for a,b in combinations(B,2))
        hist[(num[6],num[5])]+=1
        profiles[tuple(sorted(B))]+=1
    print(json.dumps(dict(matrices=len(mats),examples=len(profiles),intersection_6_5=[[i,j,n] for (i,j),n in sorted(hist.items())])))
if __name__=='__main__':main()
