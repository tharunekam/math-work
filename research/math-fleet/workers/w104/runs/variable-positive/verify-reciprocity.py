"""Certificate for failure of reciprocity of the folded trace polynomial."""
from math import comb
witnesses=(1,3,5,1,1,2,2,1,1,3,4,1,1,2,2,1)
for n in range(3,32):
    i=witnesses[n%16]; b=n-i
    assert 0<=i<=n and (2*i)<16
    assert ((i&(2*b))==0) != ((b&(2*i))==0)
    assert (comb(2*n-i,i)%2==1)==((i&(2*b))==0)
    assert (comb(2*n-b,b)%2==1)==((b&(2*i))==0)
print("All sixteen residue classes have asymmetric reflected coefficients; all small indices valid.")
