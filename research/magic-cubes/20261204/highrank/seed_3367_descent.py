"""Build the full admissible kernel and reproduce eclib's integral lattice input."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from sympy import factorint
from seed_3367 import six_root_data, projective, minimal
from column_verify import add, mul


where = Path(__file__).resolve().parent


def valuation_class(q):
    factors=Counter(factorint(abs(q.numerator)))
    factors.subtract(factorint(q.denominator))
    return {p:e%3 for p,e in factors.items() if e%3}


def main():
    v,D,d,c,P,Q1,Q2,_ = six_root_data()
    line=(where/'seed_3367_rank.txt').read_text().splitlines()[1]
    raw=line.split('[[',1)[1].rsplit(']]',1)[0]
    minimal_points=[tuple(map(F,part.strip('[]').split(','))) for part in raw.split('], [')]
    def lift(u):
        return 4*c*c*u[0],8*c**3*(u[1]+F(1,2))
    A,B,C = [lift(q) for q in minimal_points[3:]]
    nP=(P[0],-P[1])
    L,M=add(Q1,nP),add(Q2,nP)
    group=[P,L,M,A,B,C]
    T=F(0),4*D
    for S in group+[T]:
        assert S[1]**2==S[0]**3+16*D**2
    assert mul(3,T) is None
    a6=(d*d-1)//4
    sat=['rank6',0,0,1,0,a6,len(group)]
    for S in group: sat.extend(projective(minimal(S,c)))
    (where/'seed_3367_six_sat.in').write_text(' '.join(map(str,sat))+'\n')
    (where/'seed_3367_fullpoints.txt').write_text('\n'.join(' '.join(map(str,S)) for S in [P,Q1,Q2]+group+[T])+'\n')
    kernel=[L,M,add(add(P,A),B),add(A,C),mul(3,P),mul(3,A)]
    for S in kernel:
        assert not valuation_class(S[1]+4*D)
    print('basis classes P,L,M,A,B,C,T:',*[valuation_class(S[1]+4*D) for S in group+[T]],sep='\n')
    print('kernel: L,M,P+A+B,A+C,3P,3A. determinant 9. torsion exponent zero.')
    src=[str(D)]+[' '.join(map(str,S)) for S in [P,Q1,Q2]+kernel]
    (where/'seed_3367_kernel.txt').write_text('\n'.join(src)+'\n')


if __name__=='__main__':
    main()
