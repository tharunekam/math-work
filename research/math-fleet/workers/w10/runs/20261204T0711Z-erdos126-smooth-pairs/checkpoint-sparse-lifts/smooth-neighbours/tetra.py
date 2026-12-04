"""Convert complementary smooth partitions to primitive positive integer tetrahedra."""
from collections import defaultdict
from itertools import combinations,product
from functools import reduce
from math import gcd
from pathlib import Path
import sys
d=Path(__file__).resolve().parent
def generate(y):
    dic=defaultdict(list)
    for line in (d/f'balanced-{y}.txt').read_text().splitlines():
        a,b=map(int,line.split());dic[a+b].append(a-b)
    seen=set();out=[]
    for W,parts in sorted(dic.items()):
        for triple in combinations(sorted(parts),3):
            for parity in [1,-1]:
                zs=[W+sum(x*s for x,s in zip(triple,sign))for sign in product([1,-1],repeat=3) if sign[0]*sign[1]*sign[2]==parity]
                if min(zs)<=0 or len(set(zs))<4:continue
                g=reduce(gcd,zs);z=tuple(sorted(x//g for x in zs))
                if z in seen:continue
                seen.add(z);out.append((W,*triple,parity,g,*z))
    with (d/f'tetra-{y}.tsv').open('w')as f:
        for row in out:f.write(' '.join(map(str,row))+'\n')
    print(y,len(out),max((max(r[-4:])for r in out),default=0))
if __name__=='__main__':
    for y in map(int,sys.argv[1:]):generate(y)
