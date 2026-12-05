"""An arbitrary-origin positive control with known five marks and an independent small box."""
from arbitrary_origins import find
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import subprocess

a=(1,55,276);xs=[4,8,17,89,4870844];scale=lcm(*a)
out={};stats=Counter()
find([x*scale for x in xs],[-scale//z for z in a],stats,out,5)
assert out[a]==set(xs)
D=Path(__file__).parent
hist=[0]*7;data=[]
for k in range(-3,17):
    seq=[0,1]
    for _ in range(2,10):seq.append((k+2)*seq[-1]-seq[-2]+2)
    for m,n in combinations(range(1,len(seq)),2):
        if m+n>=len(seq) or gcd(m,n)>1:continue
        a,b,c=seq[m],seq[n],seq[m+n]
        if not 0<a<b<c:continue
        hits=[]
        for z in range(1,513):
            y2=(1+a*z)*(1+b*z)*(1+c*z)
            if isqrt(y2)**2==y2:hits.append(z)
        hist[min(len(hits),6)]+=1;data.append((a,b,c,hits))
r=subprocess.run([str((D/'chord-tree').resolve()),'16','9','512'],check=True,capture_output=True,text=True)
line=r.stdout.splitlines()[-1].split()
assert [int(n) for n in line[5:]]==hist and int(line[1])==len(data) and int(line[3])==sum(len(q[-1]) for q in data)
print('Five-source-mark control recovered all five with an unlisted origin. Independent brute-force grid agrees on',len(data),'models.',hist)
