"""Compare the fourteen high-precision bounds with the independent Gauss enclosures."""
import hashlib
import json
import sys
from pathlib import Path

sys.set_int_max_str_digits(0)
data=Path('periods8500.json').read_bytes()
hi=json.loads(data)
lo=json.loads(Path('periods512.json').read_text())
keys={'real_period_columns':2,'two_point_logs_rows':5}
assert hi['denominator_power_of_ten']==8500 and lo['denominator_power_of_ten']==512
assert hi.keys()=={'denominator_power_of_ten',*keys}
den=10**8500
count=0
for k,n in keys.items():
    assert len(hi[k])==n and all(len(r)==2 for r in hi[k])
    for fine,coarse in zip(hi[k],lo[k],strict=True):
        for (a,b),(c,d) in zip(fine,coarse,strict=True):
            a,b,c,d=map(int,[a,b,c,d])
            assert c*10**7988<=a<=b<=d*10**7988
            assert (b-a)*(1<<28020)<den
            count+=1
assert count==14
print(json.dumps({'coordinates':count,'width_strictly_below':'2^-28020',
                  'numeric_sha256':hashlib.sha256(data).hexdigest()},indent=2))
