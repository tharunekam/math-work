from math import isqrt
from shape_pell import solve_norm,factors


cases=0
for d in range(1,43):
    for N in (1,2,3,4,5,7,8,9,11,12,15,16,23,24,25,36,48,49,61,72):
        limit=200
        expected={(isqrt(d*v*v+N),v) for v in range(1,isqrt((limit**2-N)//d)+1)
                  if isqrt(d*v*v+N)**2==d*v*v+N}
        assert set(solve_norm(d,N,limit,factors(N)))==expected
        cases+=1

# k=(1,2,14), marks 3 and 15, D'=210+196n.  The third prospective
# pair sum, 16, is excluded modulo 7 at every member of this family.
nmax=1000000
got=set()
for U,V in solve_norm(5,995,35*isqrt(3*nmax+4),factors(995)):
    if U%35==0:
        n,r=divmod((U//35)**2-4,3)
        if not r and 0<=n<=nmax:
            assert V*V==735*n+781
            got.add(n)
expect={n for n in range(nmax+1) if isqrt(3*n+4)**2==3*n+4 and
        isqrt(735*n+781)**2==735*n+781}
assert got==expect and 4 in got
print('generalized norm comparisons',cases,'seed pair indices',sorted(got))
