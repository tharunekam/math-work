"""Validate the all-input GF(2) gcd identity against the orbit oracle."""
from orbit_certificates import buckets, irreducibles, multiplicity, multiply, remainder, polynomial_gcd

def differential(d):
    result=1
    while d:
        bit=d & -d
        result ^= result<<bit
        d-=bit
    return result ^ (1<<(result.bit_length()-1))

def compose_mod(h,p,m):
    z=0
    for b in bin(h)[2:]:
        z=multiply(z,p,m)^int(b)
    return z

count=0
for n in range(2,11):
    mod=(1<<(1<<n))|2
    for d in (1,3,5,7,13,19,23,73,115,187,665):
        images=buckets(n,d)
        for s in (i for i in range(1,n+1) if n%i==0):
            for h in irreducibles(s):
                raw=compose_mod(h,remainder(differential(d),mod),mod)
                degree=polynomial_gcd(raw,mod).bit_length()-1
                assert degree == 2*s*multiplicity(h,images.get(h,[])),(n,d,h)
                count+=1
print('Verified gcd degree and fibre sizes for',count,'(n,d,h) triples.')
