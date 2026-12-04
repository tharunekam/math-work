from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parents[1];P=R/'root/root7-direction';rel=lambda p:str(p.relative_to(R));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
D=R/'root/checkpoint18-tasks.json';tasks=json.loads(D.read_text())
par=['general/ratio2/'+k for k in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']]+['search2/ratio2-steinberg-arithmetic/projected-transfer/images.jsonl','general/ratio2/field36-work/TRUE_DIRECTIONS.md','general/ratio2/twist7-certificate/TWIST7_REDUCTION.md','root/replay_ratio2.py']
members=[p for p in P.iterdir() if p.is_file() and p.name!='DIRECTION_SHA256SUMS']+[R/x for x in par]
import os
(P/'DIRECTION_SHA256SUMS').write_text(''.join(sha(p)+'  '+os.path.relpath(p,P)+'\n' for p in sorted(members)))
for k,cmd,tar in [('sieve-input','verify_input.py','input.log'),('direction-export','run_export.py','places.jsonl'),('direction-higher-export','run_higher.py','higher-places.jsonl'),('direction-first','sieve.py','result.json'),('direction-higher','higher_sieve.py','higher-result.json')]:
 tasks[k]=dict(cwd=rel(P),target=tar,command=['@PYTHON',cmd],manifests=[[rel(P/'DIRECTION_SHA256SUMS'),rel(P)],['root/good-prime-transfer/GOOD_PRIME_SHA256SUMS','root/good-prime-transfer'],['search2/ratio2-steinberg-arithmetic/selmer-local/LOCAL_SHA256SUMS','search2/ratio2-steinberg-arithmetic/selmer-local']])
C=R/'c/ratio6/ct-conics';M=C/'type-method/TYPE_SHA256SUMS';a=json.loads((R/'root/checkpoint17-tasks.json').read_text())
def sixman():
 ms=[(M,C)]
 out={}
 while ms:
  p,b=ms.pop()
  if p in out:continue
  out[p]=sha(p)
  for line in p.read_text().splitlines():
   h,n=line.split(maxsplit=1);z=(b/n).resolve()
   assert sha(z)==h,(z,h)
   if z.name.endswith(('SHA256SUMS','.sha256')):
    # Manifests bind either their own directory or one level above it.
    first=z.read_text().splitlines()[0].split(maxsplit=1)
    for b1 in [z.parent,z.parent.parent,z.parent.parent.parent]:
     t=b1/first[1]
     if t.is_file() and sha(t)==first[0]:break
    else:raise AssertionError(z)
    ms.append((z,b1))
   else:out[z]=h
 return out
q=sixman();cmd='../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp first.gp second_reduction.gp finite_support.gp type-method/verify.gp'.split()
q.update({(C/n).resolve():sha(C/n) for n in cmd})
# Flatten the producer manifests for the task runner (upstream manifests have three anchoring conventions).
tasks['six-coordinate-free']=dict(cwd=rel(C),target='type-method/receipt.txt',command=['@GP','-fq','-s','525M',*cmd],manifests=[],extra=[rel(p) for p in sorted(q)])
D.write_text(json.dumps(tasks,indent=2)+'\n')
