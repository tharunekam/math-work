"""Drive the independent scalar C++ loop with the verified modular-grid description."""
import json
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
src=json.loads((ROOT/'deep-100000.json').read_text())
grid=json.loads((ROOT/'residue-classes.json').read_text())
p=src['extra_primes']
args=[src['last_index'],len(p),*p]
for key in sorted(grid):
    cell=grid[key]; extras=cell['other']
    args += [*map(int,key),int(cell['all_diagonal']),int(cell['all_donor_minus_one']),len(extras)]
    for j,k in extras:args += [j,k]
out=subprocess.run([sys.argv[1]],input=' '.join(map(str,args)),text=True,capture_output=True,check=True).stdout.strip()
actual,retained=map(int,out.split())
assert actual==sum(z['after_first_sieve_excluding_proved_equalities'] for z in src['rows'])
assert retained==0==sum(z['integer_sqrt_tests'] for z in src['rows'])
print(f'Independent index-first C++ scan: {actual} post-grid, non-identity cases; {retained} remaining.')
