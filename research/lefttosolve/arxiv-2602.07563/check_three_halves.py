"""Exact true-mean translation tests for the matching death moments."""
from math import comb
import json
from check_log_rectangle import K, one, zero, frac, shifted

def verify(k, m, n, u):
    old = [one]
    old_t = [one]
    previous_mean = zero
    identities = 0
    for j in range(1,k+1):
        x = one-frac(n*j,k*(n-k+j))*u
        row = [one]
        true = [one]
        scales = []
        for d in range(1,j+1):
            y = frac(d,j)
            pivot = (one-y)*x+y*(one-frac(j,m))
            t = x/pivot
            scales.append((y,t))
            row.append(((one-y)*x*(old[d] if d<j else zero)+frac(d,k)*row[-1])/pivot)
            true.append(shifted(row,-row[1],d))
        mean = row[1]
        delta = previous_mean-mean
        moved = [shifted(old_t,delta,d) for d in range(j+1)]
        err = [v-s for v,s in zip(true,moved)]
        for d,(y,t) in enumerate(scales,1):
            a = (one-y)*t
            assert true[d] == (a*moved[d]-d*t*(one-frac(1,j))*delta*true[d-1]
                               +y*t*mean*err[d-1])
            old_value = old_t[d] if d<j else zero
            remainder = sum(((1-h)*comb(d,h)*delta**h*old_t[d-h] for h in range(2,d+1)),zero)
            assert moved[d] == old_value+d*delta*moved[d-1]+remainder
            assert true[d] == (a*(old_value+remainder)-d*t*frac(d-1,j)*delta*moved[d-1]
                              +(y*t*mean-d*t*(one-frac(1,j))*delta)*err[d-1])
            identities += 1
        theta = frac(k,m)
        assert sum(comb(j,d)*theta**d*row[d] for d in range(j+1)) == sum(
            comb(j,d)*theta**d*(one+theta*mean)**(j-d)*true[d] for d in range(j+1))
        old,old_t,previous_mean = row,true,mean
    return identities

if __name__ == '__main__':
    marks = [K(1)/8,K(99,1)/100,K(1,60)/75,K(-9,4)/12,frac(999,1000)]
    tests = [(k,m,n,u) for k in range(2,11) for m,n in [(30*k,k),(100*k*k,k+1),
             (50*k,2*k),(30*k,30*k)] for u in marks]
    count = sum(verify(*c) for c in tests)
    print(json.dumps({'arithmetic':'exact Gaussian rationals','rank_range':[2,10],
          'board_price_cases':len(tests),'centered_rows':count,'old_translation_remainders':count,
          'linear_shift_cancellations':count,'terminal_factorizations':sum(k for k,*_ in tests),
          'constant_squared_check':4**2*2500*8000 < 18000**2},indent=2))
