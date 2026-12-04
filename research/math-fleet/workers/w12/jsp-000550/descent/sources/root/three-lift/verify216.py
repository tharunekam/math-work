from pathlib import Path
import json,itertools
H=Path(__file__).resolve().parent;P=H.parent/'root7-orientation';s=(P/'independent72.py').read_text();ns={'__file__':str(P/'independent72.py')};exec(s[:s.index('d=json.loads')],ns);check=ns['arithmetic']
d=json.loads((H/'cert216.json').read_text());V=[tuple(v)for v in json.loads((P/'prime829.json').read_text())['survivors']];W=[tuple(a+9*b for a,b in zip((2,0,1,7),h))for h in itertools.product(range(3),repeat=4)];full=(1<<1296)-1;live=full;bitsets=[]
for r in d['tables']:
 Vt=check(r['jacobian2'],16,V);Wt=check(r['jacobian3'],27,W);ps=set(map(tuple,r['joined']))
 a=[{z for z in ps if Vt(v,z)}for v in V];b=[{z for z in ps if Wt(w,z)}for w in W];mask=sum(1<<i for i,(x,y)in enumerate(itertools.product(a,b))if x&y);bitsets.append([r['prime'],hex(mask)]);live&=mask
assert live.bit_count()==32
dt=json.loads((H/'ternlog.json').read_text());gr=dt['generators'];lg=lambda w:tuple(sum(a*b[j]//3 for a,b in zip(w,gr))%27 for j in (0,1)); allowed={(u//3%27,v//3%27)for tz,(u,v)in dt['logs']if u%3==v%3==0}
mask=sum(1<<i for i,(v,w)in enumerate(itertools.product(V,W))if lg(w)in allowed);bitsets.append([3,hex(mask)]);live&=mask
rows=[(v,w)for i,(v,w)in enumerate(itertools.product(V,W))if live>>i&1];assert rows==[(tuple(v),tuple(w))for v,w in d['survivors']]
assert {w for v,w in rows}=={(2,0,1,25)} and live==sum(1<<(j*81+2)for j in range(16))
z0=json.loads((H/'targets.json').read_text());assert {tuple(v[:2]) for v in z0}=={(t%243,z%243)for t,z in dt['disks']}
print(json.dumps(dict(input_candidates=1296,after_four_primes=32,after_3adic=16,rows=bitsets,intersection=hex(live),mod216=[2,0,1,214],original_solved=False),indent=2))
