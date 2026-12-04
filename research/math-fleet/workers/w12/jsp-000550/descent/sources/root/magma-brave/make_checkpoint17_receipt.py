from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;R=D.parents[1];rows=[]
def add(a,b,seed,status,**kv):
 def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 rows.append(dict(input=a,input_sha256=h(R/a),output='root/magma-brave/'+b,output_sha256=h(D/b),seed=seed,status=status,**kv))
add('root/magma-brave/two-integral-three.m','two-integral-three.txt',2498594691,'The Bound=2 and DenominatorBound=6 batch timed out at 299.3 s on its first integral model. Neither of the other two inputs was reached.',completed_masks=[])
add('c/ratio6/ct-conics/oriented/reversed/oriented_principal.m','six-oriented-principal.txt',1779661183,'Magma constructed the degree-30 field and four exact oriented ideals; no generator before 299.4 s timeout.',generator_returned=False)
for mask,seed,ss in [(8404992,1779661542,2.190),(2277420,1779661545,2.080)]:
 add('general/ratio2/matching-points/small-alternates/direct_'+str(mask)+'.m','two-alt-'+str(mask)+'.txt',seed,'Known-point control returned both signed points; finite direct search on the changed degree-two model returned the empty set.',verified_control_points=2,finite_target_points=0,target_seconds=ss)
extra=D/'checkpoint17-extra-runs.json'
if extra.exists():
 for v in json.loads(extra.read_text()):add(**v)
(D/'checkpoint17-receipt.json').write_text(json.dumps(dict(browser='Brave',service='https://magma-maths.org/calc/',version='Magma V2.30-1',rows=rows),indent=2)+'\n')
