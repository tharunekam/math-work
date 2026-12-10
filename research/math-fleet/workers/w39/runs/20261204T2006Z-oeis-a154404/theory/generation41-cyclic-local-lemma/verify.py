from fractions import Fraction as F
# Exact arithmetic inputs for the hypergraph capacity and LLL.
assert 1619**2-1619*1000-1000**2>0
assert 1619**10 < 2**7*1000**10
assert 2**16==16**4 and 2*16**4>17**4
assert F(49,4)-1 >= F(56,5)
assert F(21,2)*F(16,15)==F(56,5)
# Bernoulli proof: x(1-x)^D >= x*(1-D*x) > 1/(4(D+1)).
for D in range(1001):
    x=F(1,2*(D+1));p=F(1,4*(D+1))
    assert x*(1-D*x)>p
    for r in (1,2,3,7):
        k=max(16,(28*(D+1)+r-1)//r)
        assert F(7,k*r)<=p
        assert 2**k>=16*r
print('1001 dependency bounds; 4 support sizes; exact threshold comparisons pass')
for D,r in ((2,2),(4,1),(6,2),(0,1)):
    k=max(16,(28*(D+1)+r-1)//r)
    print('D',D,'r_min',r,'k',k)
