"""Build certified affine-shift clauses from each independently replayed AP-only tree."""
from pathlib import Path
import hashlib,gzip,json,sys
D=Path(__file__).resolve().parent;OUT=D/(sys.argv[1] if len(sys.argv)>1 else '.');OUT.mkdir(exist_ok=True);sha=lambda b:hashlib.sha256(b).hexdigest()
files=sorted(list((D/'outputs').glob('*.json'))+[p for q in D.glob('seven-*') for p in q.glob('*.json')]);allrows={};wins=[];sats=[]
for f in files:
 r=json.loads(f.read_bytes())
 if r['exit']==10:
  sats.append(dict(name=f.parent.name+'/'+f.stem,lo=r['lo'],hi=r['hi'],seed=r['seed_0based'],red=r['satisfying_red_one_based'],checked=r['sat_checked_clauses']));continue
 if r['exit']!=20:continue
 n=r['n'];seed=r['seed_0based'];assert sha(gzip.decompress(f.with_suffix('.u16.gz').read_bytes()))==r['raw_sha256']
 one=set()
 for step in range(1,278):
  if (n-1)*step>277:break
  for a in range(1,279-(n-1)*step):
   for mirrored in [False,True]:
    row=tuple(sorted(a+step*((n-1-i) if mirrored else i) for i in seed));assert all(1<=v<=278 for v in row)
    one.add(row);allrows.setdefault(row,dict(source=f.parent.name+'/'+f.stem,start=a,scale=step,reflection=mirrored))
 wins.append(dict(source=f.parent.name+'/'+f.stem,n=n,seed=seed,raw_proof_sha256=r['raw_sha256'],ordinals=r['verified']['nodes'],transforms=len(one)))
catalog=dict(witnesses=wins,satisfiable=sats,rows=[dict(positive_cells=list(k),origin=v) for k,v in sorted(allrows.items())],unique=len(allrows),by_width={w:sum(len(k)==w for k in allrows) for w in sorted(set(map(len,allrows)))})
(OUT/'family.json').write_text(json.dumps(catalog,indent=2)+'\n')
raw=('p cnf 278 '+str(len(allrows))+'\n'+''.join(' '.join(map(str,[-x for x in k]+[0]))+'\n' for k in sorted(allrows))).encode();(OUT/'family.cnf').write_bytes(raw);print(len(wins),len(sats),catalog['by_width'],sha(raw))
