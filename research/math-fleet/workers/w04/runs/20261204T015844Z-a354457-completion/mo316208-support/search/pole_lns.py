"""Warm-start exact acyclic HH optimization on overlapping unblocked midpoint subsets."""
from collections import defaultdict
import json,random,subprocess,sys,time
from pathlib import Path

base=Path(__file__).resolve().parent;dir=base/'C181-pole-lns';dir.mkdir(exist_ok=True);rng=random.Random(181)
def score(p):return json.loads(p.read_text())['hh_count'] if p.exists() else -1
runs=dir/'progress.jsonl';warm=dir/'best.json';record=base/'C181-opt.incumbent.json';best=max((record,base/'C181-warm-hint.json',warm),key=score)
if best!=warm:warm.write_bytes(best.read_bytes())
for step in range(65):
    if (base/'upper-candidate.json').exists() or (dir/'upper-candidate.json').exists():break
    if score(record)>score(warm):warm.write_bytes(record.read_bytes())
    hint=json.loads(warm.read_text());by_midpoint=defaultdict(list)
    for a,b in hint['hh_edges']:by_midpoint[a+b].append([a,b])
    keep=rng.choice([.38,.48,.60,.70,.80]); chosen=[e for m in by_midpoint if rng.random()<keep for e in by_midpoint[m]]
    closed=dir/'current-fixed.json';closed.write_text(json.dumps({'hh_edges':chosen})+'\n');out=dir/f'{step}.json'
    r=subprocess.run([sys.executable,str(base/'direct_cap.py'),'--acyclic','--maximize','--hint',str(warm),'--fixed-hh',str(closed),'--threads','1','--seconds','9','--seed',str(181+step),'--output',str(out)],capture_output=True,text=True)
    if r.returncode:raise RuntimeError(r.stderr)
    candidate=out.with_suffix('.incumbent.json');old=score(warm);new=score(candidate)
    if new>old or (new==old and rng.random()<.27):warm.write_bytes(candidate.read_bytes())
    summary={'step':step,'fixed':len(chosen),'old':old,'new':new,'bound':json.loads(out.read_text())['statistics'].split('best_bound: ')[-1].splitlines()[0]}
    with runs.open('a')as handle:print(json.dumps(summary),file=handle)
    print(summary,flush=True)
