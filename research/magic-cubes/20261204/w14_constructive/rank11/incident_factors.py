"""Compute factored perpendicular cube classes and their independent 3-descent rank bounds."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import sys,ast,json
here=Path(__file__).resolve().parent
def setup(data,c):
    rows=[tuple(F(int(t[2*i]),int(t[2*i+1])) for i in range(2)) for t in (l.split() for l in Path(data).read_text().splitlines()[1:c+1])]
    items=[]
    for i,j in combinations(range(c),2):
        a,b=rows[i][0],rows[j][0];x=a.numerator*b.denominator;y=b.numerator*a.denominator
        from math import gcd
        z=gcd(x,y);x//=z;y//=z
        items.append((i,j,abs(x-y),x*x+x*y+y*y))
    with (here/f'perp{c}.gp').open('w') as f:
        print('default(factor_proven,1);',file=f)
        for i,j,s,t in items:
            print(f'F=factor({s});G=factor({t});print([{i},{j},Vec(F[,1]),Vec(F[,2]),Vec(G[,1]),Vec(G[,2])]);',file=f)
        print('quit;',file=f)
def read(c):
    sys.path.insert(0,str(here.parent.parent/'root'))
    import fixed_ratio_selmer as er
    table={}
    for line in (here/f'perp{c}.log').read_text().splitlines():
        i,j,pp,ee,qq,ff=ast.literal_eval(line);h=dict(zip(pp,ee))
        for p,e in zip(qq,ff):h[p]=h.get(p,0)+e
        f=sorted((p,e%3) for p,e in h.items() if e%3);D=prod(p**e for p,e in f)
        er.factor_exact=lambda n:f
        R=er.certificate(D)['rank_upper_bound']
        table[i,j]=[R,D,f]
    for ij,(r,d,_) in sorted(table.items(),key=lambda a:(a[1][0],a[1][1])):print(*ij,r,d)
    return table
if __name__=='__main__':
    if sys.argv[1]=='prepare':setup(sys.argv[2],int(sys.argv[3]))
    else:read(int(sys.argv[2]))
