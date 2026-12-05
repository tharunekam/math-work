from fractions import Fraction as F
from math import factorial
from pathlib import Path

def exp_lower(x, k):
    return sum(x**i/factorial(i) for i in range(k+1))

assert exp_lower(F(975,2048),4)>F(500,311)
assert exp_lower(F(347,500),6)>2
assert F(5,4)*F(189,500)/F(27,10)==F(7,40)
assert (F(7,40)*(F(157,150)-F(1,32))-F(1,32))/(12*F(347,500))>F(1,57)
assert 59**238>58**239 and 59**237<58**238
file=Path(__file__).resolve().parents[2]/'enumeration/signed-sphere-polynomials-2-1024.csv'
bad=[0,0,0,0]
levels=[set() for _ in bad]
for line in file.read_text().splitlines()[1:]:
    n,*g=map(int,line.split(','))
    N=sum(g)
    q=next(i for i in range(len(g)) if 2*sum(g[:i+1])>=N)
    assert 117*g[q]>=N
    for i in range(len(g)):
        for j in range(i+1,len(g)):
            if (j<=q and g[j]<=g[i]) or (i>=q and g[i]<=g[j]):
                for k in range(1, min(j-i,3)+1):
                    bad[k]+=1
                    levels[k].add(n)
assert bad==[0,826,137,0] and list(map(len,levels))==[0,688,137,0]
print('certified expansion 1/58, strict stride 239; exact sample crossover counts',bad)
