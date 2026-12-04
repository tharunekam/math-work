from fractions import Fraction as Q
from itertools import product
from sympy import integer_nthroot
from pathlib import Path
base=Path(__file__).resolve().parent
rows=[list(map(Q,l.split())) for l in (base.parent/'algebra'/'weighted_seed_model.txt').read_text().splitlines()]
D=rows[0][0];P0,P1,P2=rows[1:4];G=(Q(133817294987016101005867419785197860,74063303587102199822581412515786801),Q(52059599097677103929484366223511324472553315190701608,20156012532566883646446760021631062526066791809988951));U=(0,4*D)
def iscube(x):return integer_nthroot(abs(x.numerator),3)[1] and integer_nthroot(x.denominator,3)[1]
a=[p[1]+4*D for p in (P0,G,U)]
for pt in (P1,P2):assert iscube((pt[1]+4*D)/a[0]);
for i,j,k in product(range(3),repeat=3):
 x=a[0]**i*a[1]**j*a[2]**k
 if iscube(x):print(i,j,k)
