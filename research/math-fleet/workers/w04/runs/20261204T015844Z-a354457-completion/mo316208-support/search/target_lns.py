"""Insert a chosen missing port and optimize the residual exact neutral HH system."""
from collections import defaultdict
import json,random,subprocess,sys
from pathlib import Path
from direct_cap import prepare
from three_bridge import pole_table
from translated_sat import cycle_sets

base=Path(__file__).resolve().parent;directory=base/'C181-target-lns';directory.mkdir(exist_ok=True);rng=random.Random(182)
C,fixed,bulk,O,I=prepare();known=bulk+fixed
tilepaths=(base/'wide104.tiles.json',base.parent/'review/C181-rare-tiles.json')
tile_set={tuple(map(tuple,t)) for path in tilepaths for t in json.loads(path.read_text()) if all(a in O and b in I and O[a]!=I[b]for a,b in t)}
byout=defaultdict(list);byin=defaultdict(list)
for t in sorted(tile_set):
    if cycle_sets(known+list(t)):continue
    for a,b in t:byout[a].append(t);byin[b].append(t)

def score(p):return json.loads(p.read_text())['hh_count'] if p.exists() else -1
bestpath=directory/'best.json';peers=[base/'C181-opt.incumbent.json',base/'C181-pole-lns/best.json'];leading=max([bestpath,*peers],key=score)
if leading!=bestpath:bestpath.write_bytes(leading.read_bytes())
current=bestpath.read_bytes()
for step in range(50):
    if any((d/'upper-candidate.json').exists()for d in [base,directory,base/'C181-pole-lns']):break
    leading=max([bestpath,*peers],key=score)
    if score(leading)>score(bestpath):bestpath.write_bytes(leading.read_bytes());current=leading.read_bytes()
    if step%7==0:current=bestpath.read_bytes()
    previous=json.loads(current);chosen=[tuple(e) for e in previous['hh_edges']];sources=set(a for a,b in chosen);dests=set(b for a,b in chosen);groups=defaultdict(list)
    for a,b in chosen:groups[a+b].append((a,b))
    missing=sorted([(len(byout[a]),a,0)for a in set(O)-sources]+[(len(byin[b]),b,1)for b in set(I)-dests]); _,v,side=rng.choice(missing[:rng.choice([4,8,12])]);possible=(byout if side==0 else byin)[v];trials=[]
    for t in rng.sample(possible,min(55,len(possible))):
        blockedO={a for a,b in t};blockedI={b for a,b in t};keep={m:es for m,es in groups.items() if not any(a in blockedO or b in blockedI for a,b in es)}
        while True:
            cycles=cycle_sets(known+list(t)+[e for es in keep.values()for e in es]);bad={a+b for loop in cycles for a,b in loop if (a+b)in keep and (a,b) in keep[a+b]}
            if not cycles:break
            assert bad;del keep[rng.choice(sorted(bad))]
        n=len(t)+sum(map(len,keep.values()));trials.append((n+rng.random()*5,t,keep))
    if not trials:continue
    _,t,keep=max(trials,key=lambda q:q[0]);hint=list(t)+[e for es in keep.values() for e in es];rate=rng.choice([.5,.6,.7,.77]);locked=list(t)+[e for es in keep.values() if rng.random()<rate for e in es]
    assert not pole_table(hint) and not cycle_sets(known+hint)
    temp=directory/'hint.json';temp.write_text(json.dumps({'hh_edges':hint}));fixedp=directory/'fixed.json';fixedp.write_text(json.dumps({'hh_edges':locked}));out=directory/f'{step}.json'
    result=subprocess.run([sys.executable,str(base/'direct_cap.py'),'--acyclic','--maximize','--hint',str(temp),'--fixed-hh',str(fixedp),'--threads','1','--seconds','8','--seed',str(810+step),'--output',str(out)],capture_output=True,text=True)
    if result.returncode:raise RuntimeError(result.stderr)
    inc=out.with_suffix('.incumbent.json');new=score(inc);old=score(bestpath)
    if new>old:bestpath.write_bytes(inc.read_bytes())
    if inc.exists() and (new>=previous['hh_count']-3 or step%2==0):current=inc.read_bytes()
    print(step,'port',v,side,'hint',len(hint),'fixed',len(locked),'achieved',new,'best',score(bestpath),flush=True)
