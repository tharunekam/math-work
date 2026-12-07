"""Exact all-input comparison at small horizons, including arbitrary Bernoulli bias."""
from fractions import Fraction
from math import comb
import json
from ring_wait import step

def cylinders(k,p):
    q=1-p
    ratio=q**3/p
    geometric=lambda length: sum(ratio**i for i in range(length))
    white=(q**(2*k-1) + p**(1+k//2)*q**((k+1)//2)*
           (geometric(k//2)+q*geometric((k-1)//2)))
    black=p**((k+1)//2)*q**(k//2)
    return white,black

def counts(k):
    n=2*k-1
    # A ring of length 2k−1 contains the entire backward light cone through step k−1.
    tally=[[0,0] for i in range(n+1)]
    for state in range(1<<n):
        initial=state
        bit=state&1
        for t in range(1,k):
            state=step(state,n)
            if state&1!=bit:
                break
        else:
            tally[initial.bit_count()][bit]+=1
    for p in [Fraction(1,7),Fraction(1,3),Fraction(1,2),Fraction(2,3),Fraction(6,7)]:
        weighted=tuple(sum(tally[i][b]*p**i*(1-p)**(n-i) for i in range(n+1)) for b in range(2))
        assert weighted==cylinders(k,p),(k,p,weighted,cylinders(k,p))
    return {'horizon':k,'input_width':n,'rows':1<<n,'counts_by_weight':tally}
if __name__=='__main__':
    print(json.dumps([counts(k) for k in range(1,10)],indent=2))
