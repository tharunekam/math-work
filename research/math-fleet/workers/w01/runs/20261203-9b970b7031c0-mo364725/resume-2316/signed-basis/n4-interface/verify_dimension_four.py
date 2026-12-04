"""Exact two-field inequalities for both proofs of the all-size dimension-four result."""
from fractions import Fraction
from pathlib import Path
import hashlib,json

def comparison(m,clique_discount):
    # Raise L=2^(8/9) 3^(28/9 - 2m/(m-4)) and U=5(m-5)/(m-1)
    # to the positive power 9(m-4), clearing all fractional exponents.
    exponent=9*(m-4)
    lower=2**(8*(m-4))*3**(10*m-112)
    upper=Fraction(5*(m-5),m-1)**exponent
    if clique_discount:
        upper*=Fraction(24,25)**(2*exponent//3)
    assert lower>upper
    return {'m':m,'power':exponent,'strict':True}

middle=[comparison(m,False) for m in range(26,40)]
small_lhs=(6*Fraction(19,22)*Fraction(35,36))**7
small_rhs=4**7*Fraction(3,2)**4
assert small_lhs<small_rhs and Fraction(36,35)<9
compact_large=comparison(24,True)
out={'m26_through_39_unmodified_Gram_Hadamard':middle,'compact_small_N22':{'lhs':str(small_lhs),'rhs':str(small_rhs),'strict':True},'compact_large_m24':compact_large,'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(here:=Path(__file__).parent/'dimension-four-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
print('Verified all fourteen middle-range inequalities and both compact-proof comparisons.')
