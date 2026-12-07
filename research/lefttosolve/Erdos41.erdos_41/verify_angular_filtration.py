"""Exact finite checks for the counting and grid-transfer estimates."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import factorial
import json


def check_kernel(row, h):
    tuples = list(combinations_with_replacement(row, h))
    assert len({sum(xs) for xs in tuples}) == len(tuples)
    n = len(row)
    s = h * factorial(h)
    const = 3 + F(2 * s * s, 2*h-1)
    cap = max(F(a, i**h) for i,a in enumerate(row, 1))
    assert all(s*(row[j]-row[i]) >= (j-i)**h for j in range(n) for i in range(j))
    levels = []
    for r in range(1,n+1):
        q = 1 << ((r**h).bit_length()-1)
        def kernel(i,j):
            if i==j:
                return F(1)
            return min(F(1),F(q*q,(row[i]-row[j])**2))
        high = sum((kernel(i,j)/((i+1)*(j+1)) for i in range(r,n) for j in range(r,n)), F(0))
        assert high <= const*r*sum((F(1,j*j) for j in range(r+1,n+1)),F(0)) <= const
        assert all(sum((kernel(i,j) for j in range(n)),F(0)) <= const*r for i in range(n))
        low = sum((F(row[i]**2,(i+1)*r**(2*h)) for i in range(r)),F(0))
        assert low <= cap**2
        levels.append({'rank':r,'grid':q,'upper_high_milli':-(-1000*high//1)})
    return {'order':h,'sites':n,'distinct_sums':len(tuples),'rank_separations':n*(n-1)//2,
            'rational_cap':str(cap),'levels':levels}


def grid_transfer():
    # Exact circle integral for a bounded step observable on 12 uniform atoms.
    # Cell length k/12. The sliding average interpolates linearly between its vertices.
    n=12
    cases=0
    for digits in product((-1,1),repeat=n):
        target=F(sum(digits),n)
        for k in (2,3,4,6):
            vals=[F(sum(digits[(i+j)%n] for j in range(k)),k)-target for i in range(n)]
            var=sum((x*x+x*y+y*y for x,y in zip(vals,vals[1:]+vals[:1])),F(0))/(3*n)
            for origin in range(k):
                grid=sum((abs(x)**3 for x in vals[origin::k]),F(0))*k/n
                assert grid <= 8*var
                cases+=1
    return cases


def high_gap_tests():
    # Exact Fourier mass from cross pairs of the powers of four, a B3 row.
    # A fixed finite test only needs pair-gap distinctness; check it directly.
    n = 256
    row = [4**i for i in range(n)]
    positive = [row[j]-row[i] for i in range(n) for j in range(i+1,n)]
    assert len(positive) == len(set(positive))
    windows = []
    for r,t in [(16,4),(32,5),(64,4)]:
        m,n_end = r//t,r*t
        left = sum((F(1,i) for i in range(m+1,r+1)), F(0))
        right = sum((F(1,j) for j in range(2*r,n_end+1)), F(0))
        total = sum((F(1,i) for i in range(m+1,n_end+1)), F(0))
        energy = 2*left*right/(total**2)
        direct = sum((F(2,i*j) for i in range(m+1,r+1)
                      for j in range(2*r,n_end+1)), F(0))/(total**2)
        assert energy == direct
        threshold = row[2*r-1] - row[r-1]
        q = 1 << ((n_end**3).bit_length()-1)
        assert 8*q*10000**2 <= threshold
        assert energy >= F(1,5)
        windows.append({'m':m,'r':r,'n':n_end,'energy_milli_floor':int(1000*energy),
                        'projection_amplitude_upper':'1/10000'})
    return {'checked_positive_labels':len(positive),'windows':windows,
            'bounded_separator':str(F(1,8*17**4))}


rows=[(2,[0,1,4,9,15,22,32]),(3,[0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]),
      (4,[5**k for k in range(9)]),(5,[6**k for k in range(8)])]
report={'arithmetic':[check_kernel(row,h) for h,row in rows],
        'grid_origin_transfer_cases':grid_transfer(),'high_gap_tests':high_gap_tests(),
        'bounds':'Exact rational checks of rank separation, row sums, weighted concentration, low shift and sliding-to-fixed-grid transfer.'}
print(json.dumps(report,indent=2))
