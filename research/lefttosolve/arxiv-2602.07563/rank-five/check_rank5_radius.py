"""Rank-five radius by exact recovery of every standard-monomial Hurwitz coefficient."""
from math import comb, gcd, factorial
from fractions import Fraction
from pathlib import Path
from subprocess import Popen, PIPE
from rank5_coefficients import degree as d,offset
import sys

def checked(radius, executable):
    A,D=radius.numerator,radius.denominator
    kr=[[sum((-1)**(k-l)*comb(k,l)*comb(d-k,r-l) for l in range(max(0,r-d+k),min(k,r)+1))
         for k in range(d+1)] for r in range(d,-1,-1)]
    base=[{key:sum(row[k]*A**k*D**(d-k)*c[k] for k in range(d+1))
           for key,c in offset().items()} for row in kr]
    common=gcd(*(v for c in base for v in c.values()))
    b=[v//common for c in base for v in c.values()]
    T=sum(abs(x) for x in b)
    # Every determinant coefficient has absolute value <= d! T^d.
    width=64*((int(2*factorial(d)*T**d).bit_length()+63)//64)
    payload=' '.join(map(str,[d,d,width]+b))+'\n'
    p=Popen([str(executable)],stdin=PIPE,stdout=PIPE,text=True)
    p.stdin.write(payload)
    p.stdin.close()
    rows=[]
    for line in p.stdout:
        i,pos,zero,neg,least,minimum_nonconstant,origin=map(int,line.split())
        assert pos+zero+neg==(d*max(i,1)+1)**2
        rows.append(dict(order=i,positive=pos,zero=zero,negative=neg,
                         minimum=least,minimum_nonconstant=minimum_nonconstant,constant=origin))
        print('minor',i,'positive',pos,'zero',zero,'negative',neg,flush=True)
    assert p.wait()==0 and len(rows)==d+1
    return rows,common

if __name__=='__main__':
    radius=Fraction(sys.argv[1])
    rows,_=checked(radius,Path(sys.argv[2]).resolve())
    assert all(r['minimum']>0 for r in rows)
    print('Positive throughout the closed normalized disk of radius',radius)
