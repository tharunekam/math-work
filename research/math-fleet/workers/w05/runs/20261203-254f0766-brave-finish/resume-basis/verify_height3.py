"""Independent integer replay of the aligned rank-three finite certificates."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent

def systems(s):
    powers=[1<<i for i in range(s)]
    masks={sum(p) for k in range(3) for p in combinations(powers,k)}
    excluded=sorted({a-b for a in masks for b in masks if a>b})
    powers.append(1<<s)
    residuals=sorted({sum(p) for k in range(3) for p in combinations_with_replacement(powers,k)})
    return excluded,residuals

def check_dual(row):
    s,W,d,shift,price,den,claimed=row
    forbidden,es=systems(s); events=Counter()
    for e in es:
        events[shift-e]+=1
        events[shift+W-e]-=1
    keys=sorted(events);groups={};weight=0
    for i in range(len(keys)-1):
        x,y=keys[i:i+2];weight+=events[x]
        if weight:
            for b in range(x//d,(y-1)//d+1):groups[b]=max(groups.get(b,0),weight)
    cap=2*(d-1-bisect_left(forbidden,d));bound=cap*price
    for v in groups.values():
        # The kth increment of den*v*k-price*choose(k,2) is den*v-(k-1)*price.
        k=(den*v+price-1)//price
        bound+=den*v*k-price*k*(k-1)//2
    assert bound//den==claimed and claimed<W,(row,bound//den)
    return Fraction(W+2,1<<s)

def main():
    rows=json.loads((ROOT/'height3_dual_rows.json').read_text());total=sum(map(check_dual,rows),Fraction())
    print('verified rows',len(rows),'stages',rows[0][0],rows[-1][0],'cost',total,float(total))
if __name__=='__main__':main()
