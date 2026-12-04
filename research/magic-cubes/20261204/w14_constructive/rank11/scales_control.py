"""Positive control of the local scale sieve and its rational inverse."""
from pathlib import Path
from fractions import Fraction as F
from sympy import primerange
import struct,sys
from scales_verify import reconstruct
here=Path(__file__).resolve().parent
lines=(here.parent/'weighted_rank4_model.tsv').read_text().splitlines();d=int(lines[0])
P,H1,H2=[tuple(map(F,s.split())) for s in lines[1:4]];pr=[int(p) for p in primerange(7,3000) if p%3==1 and d%p][:30]
def b(P):return (P[1]+4*d)/(8*d)
k=F(92,29)
assert b(P)+k**3*(b(H2)-b(P))==b(H1)
columns=[reconstruct(b(P),b(H2),q) for q in [F(1),k]]
assert columns==[(F(1),F(456,460),F(495,460)),(F(145,460),F(81,460),F(300,460))]
print('positive control',k,columns)
if len(sys.argv)>1:
    with open(sys.argv[1],'wb') as f:
        f.write(struct.pack('=III',len(pr),3,1))
        for p in pr:f.write(struct.pack('=II',p,4*d%p))
        f.write(struct.pack('=I',3))
        for i,R in enumerate((P,H1,H2)):
            ns=[0]*12;ns[i]=1;f.write(struct.pack('=12b',*ns))
            for p in pr:
                y=R[1];o=-1 if y.denominator%p==0 else y.numerator*pow(y.denominator,-1,p)%p
                f.write(struct.pack('=h',o))
