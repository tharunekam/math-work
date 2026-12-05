"""Cross-check the seven-smooth special case against the smaller complete fibre census."""
import csv,json,runpy,sys
from pathlib import Path
P=Path(__file__).resolve().parent
calc=runpy.run_path(str(P/'verify-smooth-lengths.py'))['enumerate_lengths']
lengths=sorted(k for k in calc([2,3,5,7]) if k>2 and k%3)
with open(sys.argv[1] if len(sys.argv)>1 else P/'repunit.csv') as f:
    table={(int(r['p']),int(r['s_mod_2p']),int(r['k_mod_3p'])):int(r['roots']) for r in csv.DictReader(f)}
cert={}
for k in lengths:
    for p in (11,13):
        if k%p in (0,1):continue
        if all(table.get((p,s,k%(3*p)),0)>0 for s in range(2,2*p,2)):
            cert[k]=p
            break
assert len(cert)==len(lengths)==23
print(json.dumps(cert,indent=2))
