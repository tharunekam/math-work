"""Replay the compressed per-section prime certificates and print the combined necessary moduli."""
import json
from math import gcd,lcm
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
rows=[item for f in sys.argv[3:] for item in json.loads((ROOT/f).read_text())]
column=int(sys.argv[2]); args=[column,sum(len(x['rows']) for x in rows)];mods={s:2520 for s in ((0,3,4) if column else range(5))}
for rr in rows:
    q=rr['q'];assert rr['common_period']==2520*q and gcd(q,2520)==1
    for row in rr['rows']:
        s=row['section'];ps=row['primes_with_eliminations'];z=row['additional_nonzero_residues']
        args += [q,s,len(ps),z,*ps]
        if z==0:mods[s]=lcm(mods[s],2520*q)
out=subprocess.run([sys.argv[1]],input=' '.join(map(str,args)),text=True,check=True,capture_output=True)
assert len(out.stdout.splitlines())==sum(len(r['rows']) for r in rows)
print('Replayed',len(out.stdout.splitlines()),'tests; necessary moduli by donor section:',mods)
