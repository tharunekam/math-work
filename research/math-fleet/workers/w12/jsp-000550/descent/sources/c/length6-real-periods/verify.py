"""Bind the signed Magma points and compare the independent elliptic enclosures."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import re
import sys
sys.set_int_max_str_digits(0)
source=Path('../../general/length6-arch/mw-direct-trace.txt').read_text()
basis=json.loads(Path('basis.json').read_text())
rows=re.findall(r'generic: BASIS \[ ([^\]]+) \]',source)
assert len(rows)==4
output=[]
for label,row in zip(['2','5','10','5over2'],rows,strict=True):
    points=[list(map(int,pair)) for pair in re.findall(r'<(-?\d+), (-?\d+)>',row)]
    assert len(points)==3 and points==basis[label]
    fine=Path(f'r{label}/periods4500.json').read_bytes()
    hi=json.loads(fine)
    lo=json.loads(Path(f'r{label}/periods512.json').read_text())
    assert hi['denominator_power_of_ten']==4500 and lo['denominator_power_of_ten']==512
    n=0
    for k,size in [('real_period_columns',1),('two_point_logs_rows',4),
                   ('inverse_real_period_matrix',1),('canonical_2theta_hermitian_matrix',1)]:
        assert len(hi[k])==size
        for row0,row1 in zip(lo[k],hi[k],strict=True):
            assert len(row0)==len(row1)==1
            a,b=map(int,row0[0]); c,d=map(int,row1[0])
            assert a*10**3988<=c<=d<=b*10**3988
            assert (d-c)*(1<<14940)<10**4500
            n+=1
    def upper(row):return max(abs(Q(v,10**4500)) for v in map(int,row[0]))
    period=upper(hi['real_period_columns'][0])
    inv=upper(hi['inverse_real_period_matrix'][0])
    matrix=upper(hi['canonical_2theta_hermitian_matrix'][0])
    v=max([period]+list(map(upper,hi['two_point_logs_rows'])))
    assert v<Q(23,10) and inv<Q(3,2) and matrix<19 and v*v*matrix<100
    output.append({'ratio':label,'independently_enclosed_scalars':n,'max_width':'<2^-14940',
       'sha256':hashlib.sha256(fine).hexdigest()})
print(json.dumps(output,indent=2))
