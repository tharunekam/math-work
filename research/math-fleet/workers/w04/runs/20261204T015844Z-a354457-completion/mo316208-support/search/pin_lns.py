"""Keep individual incumbent arcs and reoptimize their partially fixed midpoint equations."""
import json,random,subprocess,sys
from pathlib import Path
base=Path(__file__).parent;d=base/'C181-pin-lns';d.mkdir(exist_ok=True);best=d/'best.json';rng=random.Random(1811)
peers=[base/'C181-opt.incumbent.json',base/'C181-prime-opt.incumbent.json',base/'C181-pole-lns/best.json',base/'C181-target-lns/best.json',best]
def score(p):return json.loads(p.read_text())['hh_count'] if p.exists() else -1
for step in range(24):
    leading=max(peers,key=score)
    if leading!=best:best.write_bytes(leading.read_bytes())
    edges=json.loads(best.read_text())['hh_edges'];f=rng.choice([.28,.37,.46,.56,.65]);pin=rng.sample(edges,round(len(edges)*f));pin_file=d/'fixed.json';pin_file.write_text(json.dumps({'hh_edges':pin}));out=d/f'{step}.json'
    cmd=[sys.executable,str(base/'direct_cap.py'),'--acyclic','--maximize','--hint',str(best),'--pin-hh',str(pin_file),'--seconds','16','--threads','1','--seed',str(step+978),'--output',str(out)]
    if step%3==2:cmd.append('--channel-primes')
    r=subprocess.run(cmd,capture_output=True,text=True)
    if r.returncode:raise RuntimeError(r.stderr)
    inc=out.with_suffix('.incumbent.json');score_inc=score(inc)
    if score_inc>score(best) or (score_inc==score(best) and rng.random()<.4):best.write_bytes(inc.read_bytes())
    print(step,len(pin),score_inc,score(best),flush=True)
    if (d/'upper-candidate.json').exists():break
