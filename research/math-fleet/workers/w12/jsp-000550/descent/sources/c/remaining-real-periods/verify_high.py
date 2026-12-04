"""Bind each high-precision enclosure to the independent Arb data and LLL scale."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
sys.set_int_max_str_digits(0)

def verify(r):
    digits,bits=(18000,48020) if r==4 else (23000,60020)
    fine=Path(f'r{r}/periods{digits}.json').read_bytes()
    hi=json.loads(fine)
    lo=json.loads(Path(f'r{r}/periods512.json').read_text())
    assert hi['denominator_power_of_ten']==digits and lo['denominator_power_of_ten']==512
    shapes={'real_period_columns':2,'two_point_logs_rows':6 if r==4 else 7}
    assert set(hi)=={'denominator_power_of_ten',*shapes}
    n=0
    for k,h in shapes.items():
        assert len(hi[k])==h and all(len(row)==2 for row in hi[k])
        for row0,row1 in zip(lo[k],hi[k],strict=True):
            for coarse,fine_interval in zip(row0,row1,strict=True):
                a,b=map(int,coarse)
                c,d=map(int,fine_interval)
                assert a*10**(digits-512)<=c<=d<=b*10**(digits-512)
                assert (d-c)*(1<<bits)<10**digits
                n+=1
    return {'coordinates':n,'width_strictly_below':f'2^-{bits}',
            'numeric_sha256':hashlib.sha256(fine).hexdigest()}
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('ratio',type=int,choices=(4,6,12))
    print(json.dumps(verify(p.parse_args().ratio),indent=2))
