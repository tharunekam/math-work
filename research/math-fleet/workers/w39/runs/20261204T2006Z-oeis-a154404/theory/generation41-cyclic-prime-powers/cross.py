from fractions import Fraction as F
# Independent convolution by the sum of exponent coordinates.
for r in range(2,6):
    for E in range(1,8):
        counts=[1]
        for _ in range(r):
            nxt=[0]*(len(counts)+E)
            for n,c in enumerate(counts):
                for j in range(1,E+1):nxt[n+j]+=c
            counts=nxt
        assert sum(counts)==E**r
        Z=sum((F(c,n) for n,c in enumerate(counts) if n),F(0))
        assert Z<=r*E**(r-1)
        if r==2:assert Z<=F(3*E,2)-sum(F(1,t) for t in range(1,E+1))
for E in range(1,101):
    S=sum((F(min(n-1,2*E+1-n),n) for n in range(2,2*E+1)),F(0))
    assert S<=F(3*E,2)-sum(F(1,t) for t in range(1,E+1))
    assert 84*S<=126*E
    if E<=5:print('edge exponent',E,'exact sum',S)
print('independent convolution and sum-multiplicity checks pass')
