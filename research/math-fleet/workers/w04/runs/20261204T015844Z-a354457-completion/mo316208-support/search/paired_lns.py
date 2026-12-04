"""Reoptimize neighborhoods in the enlarged paired model with verified feasible starting values."""
import json,random,subprocess,sys
from pathlib import Path
base=Path(__file__).resolve().parent;d=base/'C181-q8-lns';d.mkdir(exist_ok=True);rng=random.Random(819)
paths=[base/'C181-paired-walk.json',base/'C181-q8.incumbent.json',base/'C181-q8-exchange.walk.json',base/'C181-q8-exchange.json'];best=d/'best.json';start=max((p for p in paths+[best] if p.exists()),key=lambda p:json.loads(p.read_text())['score']);best.write_bytes(start.read_bytes());walk=None
for step in range(50):
    peers=[p for p in paths+[best] if p.exists()];lead=max(peers,key=lambda p:json.loads(p.read_text())['score']);best.write_bytes(lead.read_bytes());top=json.loads(best.read_text())
    if step%5==0 or walk is None:walk=json.loads(rng.choice(peers).read_text()) if step%10 else top
    if step%4==1:walk=top
    if walk['score']==100:break
    optional=walk['optional_rows'];groups=optional+[[walk['center'],1,True]];locked_rows=rng.sample(groups,int(len(groups)*rng.uniform(.35,.85)))
    es=walk['hh_edges'];locked_edges=rng.sample(es,int(len(es)*rng.uniform(.12,.52)))
    pin=d/'pins.json';pin.write_text(json.dumps({'rows':locked_rows,'edges':locked_edges}));hint=d/'hint.json';hint.write_text(json.dumps(walk));out=d/f'{step}.json'
    cmd=[sys.executable,str(base/'paired_cap.py'),'--pins',str(pin),'--hint',str(hint),'--max-pairs','8','--seconds','13','--threads','1','--seed',str(820+step),'--output',str(out)]
    if step%4==0:cmd.append('--primes')
    if step%5 in (0,2):cmd.extend(['--min-pairs',str(len(optional)//2)])
    r=subprocess.run(cmd,capture_output=True,text=True)
    if r.returncode:raise RuntimeError(r.stderr)
    inc=out.with_suffix('.incumbent.json');achieved=-1
    if inc.exists():
        cand=json.loads(inc.read_text());achieved=cand['score'];walk=cand
        if achieved>top['score']:best.write_bytes(inc.read_bytes())
    print(step,len(locked_rows),len(locked_edges),achieved,json.loads(best.read_text())['score'],flush=True)
    if (d/'upper-candidate.json').exists():break
