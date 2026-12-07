"""Continue each partially searched panel partition at its first unfinished root."""
from pathlib import Path
import argparse
import json
import re
import subprocess

root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--owners', type=int, nargs='+', required=True)
ap.add_argument('--per-pass', type=int, default=4_000_000)
ap.add_argument('--passes', type=int, default=8)
args=ap.parse_args()
lines=(root/'all-min-plus-one-470.in').read_text().splitlines()
jobs={}; i=0
while i<len(lines):
    key,n=map(int,lines[i].split())
    jobs[key]='\n'.join(lines[i:i+n+1])+'\n'
    i+=n+1
out=root/'near-470-resumed'; out.mkdir(exist_ok=True)
for record in (root/'near-one-470-700k.log').read_text().splitlines():
    cols=record.split(); case=int(cols[0])
    if cols[2]!='partial' or case//1000 not in args.owners: continue
    path=out/f'{case}.jsonl'
    previous=[json.loads(s) for s in path.read_text().splitlines()] if path.exists() else []
    if previous and previous[-1]['status']!='partial':continue
    start=previous[-1]['interrupted'] if previous else int(re.search(r'interrupted=(\d+)',record)[1])
    for _ in range(args.passes):
        proc=subprocess.run([str(root/'event-470'),str(args.per_pass),str(start)],cwd=root,input=jobs[case],text=True,capture_output=True)
        if proc.returncode: raise RuntimeError(proc.stderr)
        output=proc.stdout.strip(); cs=output.splitlines()[0].split()
        if int(cs[0])!=case: raise ValueError(output)
        status=cs[2]
        tick={'case':case,'start':start,'cap':args.per_pass,'status':status,'nodes':int(cs[1]),'raw':output,**{k:int(v) for k,v in (s.split('=') for s in cs[3:] if '=' in s)}}
        with path.open('a') as f: f.write(json.dumps(tick)+'\n')
        print(case,start,status,tick['nodes'],flush=True)
        if status!='partial': break
        nxt=tick['interrupted']
        if nxt<=start:break
        start=nxt
