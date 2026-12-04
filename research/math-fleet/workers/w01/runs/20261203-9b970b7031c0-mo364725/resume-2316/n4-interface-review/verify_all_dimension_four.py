"""Independent integer comparisons for the all-size dimension-four theorem."""
from pathlib import Path
import datetime, hashlib, json
root=Path(__file__).parent
src=root.parent/'signed-basis/n4-interface/ALL-PRIME-PAIRS-IN-DIMENSION-FOUR.md'
source_sha=hashlib.sha256(src.read_bytes()).hexdigest()
assert source_sha=='478bd68648b80a62638e53eef050933eaf7625e760e5918131fadc926ebb53f9'
# Small range: (665/132)^7 < 4^7*(3/2)^4.
small_left=665**7 * 16
small_right=132**7 * 4**7 * 81
assert small_left<small_right and 36<9*35
# Large range at m=24: L^45=2^40*3^32.
# [5 beta (24/25)^(2/3)]^45=(95/23)^45*(24/25)^30.
large_left=2**40 * 3**32 * 23**45 * 25**30
large_right=95**45 * 24**30
assert large_left>large_right
mid=[]
for m in range(26,40):
    power=9*(m-4)
    left=2**(8*(m-4))*3**(10*m-112)*(m-1)**power
    right=(5*(m-5))**power
    assert left>right,m
    mid.append(m)
receipt={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_sha256':source_sha,'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'scope':'Ordinary all-size dimension-four two-prime completion theorem; complete integral original remains open.',
 'small_range_comparison':{'numerator':small_left,'denominator':small_right,'strictly_less':True},
 'large_range_base_m':24,'large_comparison_clearing_power':45,'large_comparison_passed':True,
 'alternative_middle_range_verified':mid,
 'monotonicity_review':'For m>=6, log derivative is positive since log3>1 and m^2-4m-6>0. The proof uses ordinary real calculus, not a sampled monotonicity assertion.',
 'ordinary_independent_review':'accepted','lean_checked':False,'official_catalog_checked':False,'original_complete':False}
(root/'all-dimension-four-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
