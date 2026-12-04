"""All 22 length-seven ratios through reduced denominator 10^1000."""
from pathlib import Path
from hashlib import sha256
import json
import sys
p=Path(__file__).resolve().parents[2]/'search2'/'complete_directions_v3.py'
sys.path.insert(0,str(p.parent))
from complete_directions_v3 import all_ratios,run
if __name__=='__main__':
    r=run(7,10**1000,all_ratios(7),2025)
    assert r['ratios']==22 and not any(v['equal'] for v in r['solutions'])
    print(json.dumps(dict(source_sha256=sha256(p.read_bytes()).hexdigest(),
        maximum_denominator_decimal_exponent=1000,root_isolation_decimal_digits=2025,result=r),indent=2))
