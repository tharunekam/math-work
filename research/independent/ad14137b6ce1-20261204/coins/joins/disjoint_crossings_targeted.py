"""Serialize wide counter receipts together with the complete pruning dependencies."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
from disjoint_crossings import run
HERE=Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('executable',type=Path);ap.add_argument('budget_lo',type=int);ap.add_argument('budget_hi',type=int)
    ap.add_argument('width_lo',type=int);ap.add_argument('width_hi',type=int);ap.add_argument('output',type=Path)
    ap.add_argument('--jobs',type=int,default=2)
    a=ap.parse_args();temp=a.output.with_suffix('.partial')
    run(a.executable,a.budget_lo,a.budget_hi,a.width_lo,a.width_hi,temp,a.jobs)
    r=json.loads(temp.read_text())
    r['base_recurrence_sha256']=r.pop('source_sha256')
    r['source_sha256']=sha256(a.executable.with_suffix('.cpp').read_bytes()).hexdigest()
    r['components_sha256']={n:sha256((HERE/n).read_bytes()).hexdigest() for n in
        ('exact_crossing_wide.hpp','build_crossing_wide.py','crossing_target_filter.hpp',
         'build_crossing_targeted.py','disjoint_crossings.py','disjoint_crossings_targeted.py')}
    temp.write_text(json.dumps(r,indent=1)+'\n');temp.replace(a.output)
if __name__=='__main__':main()
