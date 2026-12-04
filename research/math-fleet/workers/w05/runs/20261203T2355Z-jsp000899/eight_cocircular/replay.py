"""Rebuild every output in memory, verify byte equality, and emit source-bound receipts."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import hashlib,json,subprocess,sys
import sympy

R=Path('research/eight_cocircular')
sha=lambda data:hashlib.sha256(data).hexdigest()

def check(t):
    src,opts,dest=t
    cmd=[sys.executable,str(R/src),*map(str,opts)];p=subprocess.run(cmd,capture_output=True)
    assert p.returncode==0,(src,opts,p.stderr);assert p.stdout==(R/dest).read_bytes() and not p.stderr,(src,opts,dest)
    return {'argv':cmd,'exit_status':p.returncode,'output':str(R/dest),'sha256':sha(p.stdout),'stderr_bytes':len(p.stderr)}


def main():
    jobs=[('arithmetic_progression.py',[],'arithmetic_progression.json'),('square_phase.py',[],'square_phase.json')]
    for h,t in ((2,4),(3,3),(4,2),(5,2)):
        for e,s in product(range(t),range(1+(h%2==0))):jobs.append(('coset_progressions.py',[h,t,e,s],f'strata/{h}-{t}-{e}-{s}.json'))
    for m in range(8,17):jobs.append(('finite_rings.py',[m],f'finite/{m}.json'))
    with ThreadPoolExecutor(max_workers=3) as pool:runs=list(pool.map(check,jobs))
    runs.append(check(('verify_phases.py',[],'phase_checks.json')))
    files=[*R.glob('*.py'),R/'proof.md',Path('research/cocircular_support/proof.md'),Path('research/cocircular_support/receipts.json'),Path('research/pentagon_d7/proof.md'),Path('research/pentagon_d7/receipts.json'),Path('research/dihedral/geometry.md'),Path('research/dihedral/even_exact.py'),Path('research/dihedral/even_exact_32.jsonl'),Path('research/dihedral/two_rings.py'),Path('research/dihedral/two_rings_64.json')]
    return {'scope':'Every set of sixteen points in the real plane, no three collinear, with at least eight cocircular points determines at least eight distances. No unrestricted solution.','python':sys.version,'sympy':sympy.__version__,'source_sha256':{str(p):sha(p.read_bytes()) for p in sorted(files)},'primary_sources':['https://arxiv.org/abs/1303.3539','https://arxiv.org/abs/math/0508179'],'commands':runs}


if __name__=='__main__':print(json.dumps(main(),indent=2))
