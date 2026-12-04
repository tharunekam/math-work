"""Exhaust the listed mutually disjoint residue classes with an exact prime-witness stream."""
import json,subprocess,sys
from pathlib import Path
offset,stride,stop=map(int,sys.argv[1:])
job=json.loads(Path('ranked-exact-cells.json').read_text())
for i in range(offset,stop,stride):
    cell=job['leaders'][i]
    stem='ranked-exact-'+str(i+1).zfill(2)
    args=['./bulk_witness',str(job['lo']),str(job['hi']),str(cell['r']),str(job['modulus']),'4000000','64','4','-']
    with open(stem+'.jsonl','wb') as out,open(stem+'.log','wb') as err:
        subprocess.run(args,stdout=out,stderr=err,check=True)
    lines=Path(stem+'.jsonl').read_text().splitlines();last=json.loads(lines[-1])
    print(json.dumps({'cell':i+1,'modulus':job['modulus'],'residue':cell['r'],'records':last['whole_progression_checked'],'histogram':last['histogram_clamped'],'witness_stream_sha256':last['witness_stream_sha256']}),flush=True)
