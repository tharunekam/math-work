"""An unconditional upper bound for c by minimal fractional ideal classes."""
from collections import Counter
from fractions import Fraction
from math import factorial
import json
from frobenius import OLD,records
from verify import action_table
from intervals import I,PI

def main():
    _,types,_,_=action_table();degree=36
    discriminant=137866897975685460138806651501894805722581286784099942400000000000000000000000000000000000000
    s=I(Fraction(28,25));ln=lambda x:x.monotone('ln');ex=lambda x:x.monotone('exp')
    logB=ln(I(factorial(36)))-36*ln(I(36))+18*ln(4/PI)+ln(I(discriminant))/2
    known=Counter((p,f) for p,j,f,_ in records('projected-units/divisor_rows.jsonl') if (p,j) not in [(4679,18),(4877,1)]);assert sum(known.values())==569
    n=8192;z=sum((ex(-s*ln(I(j))) for j in range(1,n+1)),I(0))+ex((1-s)*ln(I(n)))/(s-1)
    # Complete rational Euler product bounds the omitted degree-36 tail.
    bound=s*logB+36*ln(z);done=0
    for row in records('prime_data.jsonl'):
        p=row[0];q=ex(-s*ln(I(p)));bound+=36*ln(1-q);done+=1
        if len(row)==3:continue
        for f,count in Counter(types[tuple(row[1])][1]).items():
            count-=known[p,f]; assert count>=0
            if count:
                power=I(1)
                for _ in range(f):power=power*q
                bound+=count*ln(1+power)
    upper=(bound/ln(I(2))).hi
    assert done==17984 and upper<131*10**24
    print(json.dumps({'log2_class_quotient_upper':I(upper,upper).bounds()[1],'unconditional_c_upper':130,'s':'28/25','excluded_individual_prime_ideals':sum(known.values())},indent=2))
if __name__=='__main__':main()
