"""Verify the finite product comparison for the fresh-prime row diagnostic."""
import hashlib
import json
import math
from pathlib import Path

root=Path(__file__).resolve().parent
rows=[tuple(map(int,line.split())) for line in (root/'image-sizes.tsv').read_text().splitlines()]
images=[m for p,j,m in rows if p<=30285]
num=math.prod(m-1 for m in images)
den=math.prod(images)
assert 21*num>den and 20*num<den and len(images)==3235
prior=json.loads((root.parent/'finite-height-costs.json').read_text())[-1]
assert prior['target_bits']==131072
odd=(prior['t_max_safe']+1).bit_length()-1
nrows=prior['distinct_surviving_rows']-odd
assert nrows==16974
result={'x':30285,'eligible_even_rows_lower_bound':nrows,'eligible_odd_rows_upper_bound':odd,
        'number_fresh_primes':len(images),'product_gt_one_over_21':21*num>den,
        'product_gt_one_over_20':20*num>den,'bit_lengths':[num.bit_length(),den.bit_length()],
        'raw_image_table_sha256':hashlib.sha256((root/'image-sizes.tsv').read_bytes()).hexdigest()}
assert result==json.loads((root/'diagnostic.json').read_text())
print('Verified rational product bound and prior row count.')
