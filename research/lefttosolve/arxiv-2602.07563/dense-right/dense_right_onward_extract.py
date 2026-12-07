"""Extract a finite exact dyadic prefix from completed physical cell receipts."""
from pathlib import Path
from fractions import Fraction
import sys
source, endpoint, stem = sys.argv[1:]
end = Fraction(endpoint)
accepted = []
for line in Path(source).read_text().splitlines():
    fields = line.split()
    if len(fields) < 9 or fields[4:6] != ['0', 'PASS']:
        continue
    d,j,n,m = map(int,fields[:4])
    l,r = Fraction(j,2**d),Fraction(j+1,2**d)
    if r <= end:
        accepted.append((l,r,line))
accepted.sort()
cursor = Fraction(0)
for l,r,line in accepted:
    if l != cursor:
        raise ValueError(f'coverage breaks after {cursor}, next left {l}')
    cursor = r
if cursor != end:
    raise ValueError(f'coverage ends at {cursor}, target {end}')
stem = Path(stem)
stem.with_suffix('.txt').write_text(''.join(' '.join(line.split()[:4])+'\n' for _,_,line in accepted))
stem.with_suffix('.log').write_text(''.join(line+'\n' for _,_,line in accepted))
print(f'Exact tile [0,{end}], {len(accepted)} accepted intervals.')
