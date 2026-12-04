"""Wide counter entry point, linking generated C++ hash to the source components."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
from disjoint_crossings import run
HERE=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('executable',type=Path);ap.add_argument('budget_lo',type=int);ap.add_argument('budget_hi',type=int)
    ap.add_argument('width_lo',type=int);ap.add_argument('width_hi',type=int);ap.add_argument('output',type=Path)
    ap.add_argument('--jobs',type=int,default=2);ap.add_argument('--verify-mass',action='store_true')
    a=ap.parse_args(); interim=a.output.with_suffix('.partial')
    run(a.executable,a.budget_lo,a.budget_hi,a.width_lo,a.width_hi,interim,a.jobs,a.verify_mass)
    result=json.loads(interim.read_text())
    result['base_recurrence_sha256']=result.pop('source_sha256')
    result['source_sha256']=sha256(a.executable.with_suffix('.cpp').read_bytes()).hexdigest()
    result['components_sha256']={p:sha256((HERE/p).read_bytes()).hexdigest()
                                 for p in ['exact_crossing_wide.hpp','build_crossing_wide.py',
                                           'disjoint_crossings.py','disjoint_crossings_wide.py']}
    interim.write_text(json.dumps(result,indent=1)+'\n')
    interim.replace(a.output)
if __name__=='__main__':main()
