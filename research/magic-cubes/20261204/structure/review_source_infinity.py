"""Count extra finite covariant x values from projective source points at infinity."""
from fractions import Fraction as Q
from collections import defaultdict
from sympy import primerange
import sys
n_fib=0;n_pr=0;n_extra=0;n_affected=0
for line in open(sys.argv[1]):
    tok=line.split();z0,a30,b00,k0,r0=map(Q,tok[:5]);gen=[Q(v) for v in tok[6:]]
    n_fib+=1
    for p in [p for p in primerange(997,2000) if p%3==1][:44]:
        if any(v.denominator%p==0 for v in [z0,a30,b00,k0,r0]+gen):continue
        m=lambda q:q.numerator*pow(q.denominator,-1,p)%p
        z,a3,b0,k,r=map(m,(z0,a30,b00,k0,r0))
        if not k or (b0+a3*a3*pow(4,-1,p))%p==0:continue
        coeff=[-17*z**3+3*z*z-3*z+1,-129*z**3-9*z*z-27*z-3,-69*z**3+9*z*z+9*z+3,-z**3-3*z*z+21*z-1];A,B,C,D=[v%p for v in coeff]
        if not A:continue
        H2=(B*B-3*A*C)%p;H1=(B*C-9*A*D)%p;H0=(C*C-3*B*D)%p
        sq={v*v%p for v in range(p)};cb=defaultdict(list)
        for w in range(p):cb[w**3%p].append(w)
        known=set()
        for u in list(cb):
            if ((3*z*z+1)*u-1)*pow(3,-1,p)%p not in sq:continue
            f=((A*u+B)*u*u+C*u+D)%p
            h=(H2*u*u+H1*u+H0)%p
            for w in cb.get(f,[]):
                if w:known.add(4*h*pow(w,-2,p)%p)
        # The x-shift and scale are bijections in each retained residue field.
        extra={4*H2*pow(w,-2,p)%p for w in cb.get(A,[]) if w}-known
        n_pr+=1;n_extra+=len(extra);n_affected+=bool(extra)
print(n_fib,'fibres,',n_pr,'good parameter-prime pairs,',n_affected,'affected pairs,',n_extra,'new finite X residues from source infinity')
