"""Recompute every original-prefix score, reflect its overlap, and generate ordinary Lean catalogue checks."""
from pathlib import Path
from hashlib import sha256
import os,json,sys
root=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
src=root/'exact102-native.txt';assert sha256(src.read_bytes()).hexdigest()=='f8ff04d6ff0716e192c60c3a8bdbf73a72f899f7bc072efa02e3f1224a182bbb'
R=[tuple(map(int,s.split())) for s in src.read_text().splitlines()];assert len(R)==len(set(R))==3208
E={b+i for b in (0,17,34) for i in range(3)}
rows=[r for r in R if not set(r)&E and sum(p<17 for p in r)==1 and sum(17<=p<34 for p in r)==1]
S=sorted({tuple(p-37 for p in r if p>=37) for r in rows})
w=[4,4,4,4,4,4,4,4,4,3,4,4,3,3,4,3,2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,-1]
a=w+[0]+[-i for i in reversed(w)]
assert len(rows)==1421 and len(S)==1059 and all(len(z)==6 and max(z)<65 for z in S)
sc=[sum(a[i] for i in z) for z in S];assert min(sc)==1 and max(sc)==13
assert not set(S)&{tuple(64-i for i in reversed(z)) for z in S}
masks=[sum(1<<i for i in z) for z in S];assert len(masks)==len(set(masks))
mods=[]
for j in range(0,len(masks),24):
 group=masks[j:j+24];id=f'{j//24:03}';name='Indicator'+id;mods.append(name)
 lean='import Orientation139\n\nnamespace Green17Orientation139\nset_option maxHeartbeats 0\nset_option maxRecDepth 131072\n\n'
 lean+=f'def masks{id} : List Nat := ['+','.join(map(str,group))+']\n'
 lean+=f'theorem shapes{id} : masks{id}.all (fun m => decide (0<score (fun p => m.testBit (p-37))))=true := by decide +kernel\n'
 lean+=f'#print axioms shapes{id}\nend Green17Orientation139\n'
 (out/(name+'.lean')).write_text(lean)
manifest={'original_filter_source_sha256':sha256(src.read_bytes()).hexdigest(),'raw_patterns':len(R),'filtered':len(rows),'distinct_centers':len(S),'reflection_intersection':0,'integer_scores':[min(sc),max(sc)],'modules':mods,'source_sha256':{n:sha256((out/(n+'.lean')).read_bytes()).hexdigest() for n in mods},'scope':'Exact known catalogue only; completeness of all qualifying 102-cell models remains separate.'}
(out/'indicator-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items() if k not in ['modules','source_sha256']}))
