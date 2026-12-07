"""Count disjoint left-census shards and use the original aggregate as an independent check."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('population',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('first_border',type=int)
parser.add_argument('end_border',type=int)
parser.add_argument('--part',type=int,choices=range(8))
args=parser.parse_args()
root=Path(__file__).resolve().parent
population=args.population.resolve();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def save(path,data):
    temporary=path.with_suffix('.json.tmp')
    temporary.write_text(json.dumps(data,indent=2)+'\n')
    temporary.replace(path)

sources={f:sha(root/f) for f in ['join_shard.cpp','frontier_search.hpp','census.hpp','run.py']}
manifest=json.loads((population/'manifest.json').read_bytes())
inputs=[]; cursor=0
for c in manifest['chunks']:
    p=population/c['name']
    if sha(p)!=c['sha256'] or c['first']!=cursor or c['first']>=c['stop']:raise ValueError(c['name'])
    inputs.extend([str(p),str(c['prior'])]);cursor=c['stop']
if cursor!=8281508 or len(manifest['chunks'])!=8 or not 0<=args.first_border<args.end_border<=2**22:
    raise ValueError('domain')
binary=out/'join_shard'
cc=['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',str(root/'join_shard.cpp'),'-o',str(binary)]
subprocess.run(cc,check=True)
records=[]
for k,c in enumerate(manifest['chunks']):
    if args.part is not None and k!=args.part:continue
    bounds=[args.first_border,args.end_border,c['first'],c['stop']]
    path=out/f'part-{k}-{args.first_border}-{args.end_border}.json'
    if path.exists():
        try:cached=json.loads(path.read_bytes())
        except (OSError,ValueError):cached={}
        if cached.get('exit_status')==0 and cached.get('bounds')==bounds and cached.get('sources')==sources and cached.get('population_sha256')==manifest['unpacked_uint64_le_sha256']:
            records.append(cached);continue
    command=[str(binary),*inputs,*map(str,bounds)]
    start=time.monotonic();p=subprocess.run(command,capture_output=True,text=True)
    report=dict(compile=cc,command=command,sources=sources,part=k,bounds=bounds,seconds=round(time.monotonic()-start,3),
                exit_status=p.returncode,stdout=p.stdout,stderr=p.stderr,population_sha256=manifest['unpacked_uint64_le_sha256'])
    if p.returncode or p.stderr:
        save(path,report);raise RuntimeError(f'shard {k} exited {p.returncode}: {p.stderr}')
    values,steps=[list(map(int,line.split())) for line in p.stdout.splitlines()]
    if len(values)!=8 or values[:4]!=bounds or values[6] or len(steps)!=29 or sum(steps)!=values[5]:
        raise ValueError(p.stdout)
    report.update(forward_pairs=values[4],physical_joint_pairs=values[5],free_pairs=values[6],
                  fingerprint_mod_2pow64=values[7],witness_counts_by_step=steps)
    save(path,report);records.append(report);print(k,values[4:],flush=True)
if args.part is None:
    total=dict(forward_pairs=sum(r['forward_pairs'] for r in records),joint_pairs=sum(r['physical_joint_pairs'] for r in records),
               free_pairs=sum(r['free_pairs'] for r in records),fingerprint=sum(r['fingerprint_mod_2pow64'] for r in records)%2**64,
               witness_counts_by_step=[sum(r['witness_counts_by_step'][i] for r in records) for i in range(29)])
    if (args.first_border,args.end_border)==(0,65536):
        if (total['forward_pairs'],total['joint_pairs'],total['fingerprint'])!=(806821094,167486,10183344280679234142):raise ValueError(total)
    if (args.first_border,args.end_border)==(0,2**22) and total['forward_pairs']!=13147146896:
        raise ValueError(total)
    save(out/f'total-{args.first_border}-{args.end_border}.json',dict(exit_status=0,rows=cursor,borders=[args.first_border,args.end_border],parts=8,totals=total))
    print(total,flush=True)
