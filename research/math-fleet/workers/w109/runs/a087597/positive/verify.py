"""Independently check every positive witness and test the reduction's first two samples."""
from pathlib import Path
from math import isqrt
from collections import Counter

here = Path(__file__).resolve().parent
def triangular(n):
    return n * (n + 1) // 2

def digit_difference(n):
    word = str(n)
    return int("".join(str(abs(int(x)-int(y))) for x,y in zip(word, word[1:])) or "0")

def digit_count(n):
    # Positive leading digit of the reduced word excludes zero as its value.
    return len(str(n))

data = [tuple(map(int,line.split())) for f in sorted(here.glob("range-*.txt"))
        for line in f.read_text().splitlines()]
assert data == sorted(set(data))
for n,m,j,d in data:
    assert triangular(n)==m and digit_difference(m)==d==triangular(j)
oeis = [int(row.split()[1]) for row in (here / "oeis-bfile.txt").read_text().splitlines() if row and row[0].isdigit()]
assert [v[1] for v in data[:len(oeis)]]==oeis
print(f"Exact positive witnesses: {len(data)}. First {len(oeis)} match Robert Israel's published table.")
survivors=[]
pairs=Counter()
for i,m0,j,d0 in data:
    if not m0: continue
    for i1,m1,j1,d1 in data:
        width2=digit_count(m1)-digit_count(m0)
        if i1<=i or j1<=j or width2<2 or width2%2: continue
        q=10**(width2//2)
        n2=i1+q*(i1-i)
        j2=j1+q*(j1-j)
        pairs[q]+=1
        if digit_difference(triangular(n2))==triangular(j2):
            survivors.append((i,i1,n2,j,j1,j2,width2//2))
print("Eligible first two indices by decimal block base:",sorted(pairs.items()))
print("Pairs checked:",sum(pairs.values()))
print("Surviving third-index equalities:",survivors)
