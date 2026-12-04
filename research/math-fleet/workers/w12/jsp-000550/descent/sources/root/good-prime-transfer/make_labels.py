"""Reconstruct orbit labels at the actual principal-ideal primes, by residue embeddings."""
from pathlib import Path
import json,subprocess,sys,tempfile
P=Path(__file__).resolve().parent;sys.path.insert(0,str(P.parent))
from replay_ratio2 import GP,ENV,LANE
D=LANE/'search2/ratio2-steinberg-arithmetic';src=(D/'ideal-descent/orbit_labels.gp').read_text()
qs=sorted({json.loads(s)[0] for s in (D/'projected-units/divisor_rows.jsonl').read_text().splitlines()});assert len(qs)==306
assert src.count('qs=readvec("shared_primes.json")[1];')==1
src=src[:src.index('qs=readvec("shared_primes.json")[1];')]+f'qs={qs};for(i=1,#qs,my(p=qs[i]);iferr(vv=masks(p),E,print([p,[]]);next);print([p,vv]));\n'
with tempfile.NamedTemporaryFile(suffix='.gp',mode='w') as f:
 f.write(src);f.flush()
 r=subprocess.run([str(GP),'-fq','-s','145M',f.name],cwd=D/'ideal-descent',env=ENV,capture_output=True,timeout=1200)
assert r.returncode==0 and not r.stderr,r.stderr[:500]
v=[json.loads(l) for l in r.stdout.decode().splitlines()];assert [p for p,ms in v]==qs
for p,ms in v:
 if ms:assert sum(ms)==(1<<36)-1 and sum(m.bit_count() for m in ms)==36
print(r.stdout.decode(),end='')
