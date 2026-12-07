"""Resume exact finite star searches from undamaged, finished per-pivot rows."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ap=argparse.ArgumentParser()
ap.add_argument('solver');ap.add_argument('directory');ap.add_argument('first',type=int);ap.add_argument('last',type=int)
ap.add_argument('--budget',type=int,default=2000000);args=ap.parse_args();root=Path(args.directory);root.mkdir(exist_ok=True)
orbits=json.load(open('pivot-orbits.json'))
for i in range(args.first,args.last+1):
    for orbit in orbits[i]['orbits']:
        z=min(orbit);suffix=f'{i:02}-{z:04}.tsv';target=root/suffix
        if target.exists() and target.read_text().strip().split()[-1]=='excluded':continue
        with tempfile.TemporaryDirectory(dir=root) as temp:
            part=Path(temp)/'proof.tsv'
            run=subprocess.run([str(Path(args.solver).resolve()),'all22.tsv',str(part),str(i),str(i),str(z),str(args.budget)],stdout=subprocess.DEVNULL)
            if run.returncode or not part.exists():raise SystemExit(f'failure on ({i},{z}), exit {run.returncode}')
            r=part.read_text().split()
            if len(r)!=10 or tuple(map(int,r[:2]))!=(i,z):raise ValueError((i,z,r))
            os.replace(part,target)
        print(i,z,r[-3],r[-1],flush=True)
