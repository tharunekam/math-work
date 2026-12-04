"""Write exact signed-count receipts from the independent finite price-gap automaton."""
import argparse
from hashlib import sha256
from pathlib import Path
import json
from disjoint_crossings import run
HERE=Path(__file__).resolve().parent

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('exe',type=Path);p.add_argument('m0',type=int);p.add_argument('m1',type=int)
    p.add_argument('w0',type=int);p.add_argument('w1',type=int);p.add_argument('output',type=Path)
    p.add_argument('--jobs',type=int,default=2);p.add_argument('--limbs',type=int,default=5)
    p.add_argument('--verify-mass',action='store_true')
    x=p.parse_args();t=x.output.with_suffix('.partial')
    run(x.exe,x.m0,x.m1,x.w0,x.w1,t,x.jobs,x.verify_mass)
    r=json.loads(t.read_text());r['source_sha256']=sha256((HERE/'endpoint_crossing.cpp').read_bytes()).hexdigest()
    r['dependencies_sha256']={n:sha256((HERE/n).read_bytes()).hexdigest() for n in
                               ('exact_crossing_wide.hpp','disjoint_crossings.py','disjoint_endpoint_counts.py')}
    r['executable_sha256']=sha256(x.exe.read_bytes()).hexdigest()
    r['count_limbs']=x.limbs
    t.write_text(json.dumps(r,indent=1)+'\n');t.replace(x.output)
