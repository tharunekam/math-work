"""Look for a failed adjacent-inversion proof, independently of the target search."""
from itertools import permutations
from verify import PRIMES, ryser
for n in range(3,8):
    seen=0
    for x in permutations(PRIMES[:n-1]):
        for i,(a,b) in enumerate(zip(x,x[1:])):
            if a<=b:
                continue
            y=x[:i]+(b,a)+x[i+2:]
            seen+=1
            if ryser(y)>ryser(x):
                print('sorting an adjacent inversion can increase the permanent',
                      'n=',n,'inverted=',x,'sorted_pair=',y,'P_before=',ryser(x),
                      'P_after=',ryser(y),'canonical=',ryser(PRIMES[:n-1]))
                raise SystemExit(0)
    print(n,seen,'all tested exchanges are nonincreasing')
