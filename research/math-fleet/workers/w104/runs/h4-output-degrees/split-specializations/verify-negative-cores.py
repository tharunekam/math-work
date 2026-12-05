"""Independent binary Frobenius-gcd check for the rational specializations and chosen roots."""
from pathlib import Path
from math import gcd,lcm
import json,runpy,sys
ROOT=Path(__file__).resolve().parent
V=runpy.run_path(str(ROOT/'verify-partial-roots.py'))
def times(a,b):
    out=0
    while b:
        if b&1:out^=a
        a<<=1;b>>=1
    return out
def power(a,n):
    z=1
    while n:
        if n&1:z=times(z,a)
        a=V['square'](a);n>>=1
    return z
def specialization(s,h):
    D=V['Dpoly'](s);B=times(1<<s,power(3,s));e=V['check_h'](h)
    assert V['pgcd'](D,B)==1
    P=0
    for j in range(e+1):
        if h>>j&1:P^=times(power(D,j),power(B,e-j))
    assert P.bit_length()-1==2*s*e
    return e,P
def verify(row):
    s=row['s'];G=0
    for w in row['witnesses']:
        e,P=specialization(s,int(w['h'],16));counts={int(i):v for i,v in w['degrees'].items()}
        assert all(i%e==0 for i in counts) and sum(i*v for i,v in counts.items())==2*s*e
        assert V['degree_counts'](P,counts)==counts
        L=lcm(*counts);G=gcd(G,L)
        assert w['lcm']==L and w['bound']==G
    assert G==row['bound'] and G>0
    if 2%G==0:assert row['even_lower']==2*s
    elif row['partial']:
        w=row['partial'];e,P=specialization(s,int(w['h'],16));counts={int(i):v for i,v in w['selected'].items()}
        assert w['degree']==e and all(i%e==0 for i in counts)
        assert V['degree_counts'](P,counts)==counts
        L=lcm(*counts);assert L==w['extension'] and 2%gcd(G,L)==0
        assert sum((i//e)*v for i,v in counts.items())==row['even_lower']==w['lower']
    return s,row['even_lower'],G
if __name__=='__main__':
    for r in json.load(open(sys.argv[1])):print(*verify(r),flush=True)
