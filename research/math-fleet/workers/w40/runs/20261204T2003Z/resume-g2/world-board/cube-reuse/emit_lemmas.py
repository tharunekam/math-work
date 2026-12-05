from pathlib import Path
import json,zlib,sys
import sys
d=Path(sys.argv[1]).resolve();data=json.loads((d/'all-core-proofs.json').read_text());inp=[[int(y)for y in x.split()[:-1]] for x in (d/'rows.cnf').read_text().splitlines()[1:]]
sels=[r for r in data if r['hints']<=25];required=set()
steps={}
for a in sels:
 lines=json.loads(zlib.decompress((d/'core-proofs'/("p%d.json.z"%a['case'])).read_bytes()))
 ids={i for _,_,hh in lines for i in hh if i<=8779}
 steps[a['case']]=sorted(ids);required|=ids
p=d/'SmallCoreLemmas.lean'
def lit(i):return f'({abs(i)-1},{"true" if i>0 else "false"})'
def pred(i):return f'v {abs(i)-1} = {"true" if i>0 else "false"}'
out=['import Common','namespace W40SmallCore','open W40PackedBoard W40Joint','set_option maxRecDepth 10000','set_option maxHeartbeats 2000000','']
for n in sorted(required):
 target='['+','.join(map(lit,inp[n-1]))+']'
 out+=[f'private theorem numeric{n} : read {n-1} = {target} := by decide +kernel',f'private theorem fact{n} (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : '+(' ∨ '.join(map(pred,inp[n-1])))+' := by',f'  have h := rows {n-1}',f'  rw [numeric{n}] at h',f'  simpa [modelsClause] using h','']
for a in sels:
 k=a['case'];c=a['cube']
 out+=[f'theorem core{k} (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))', *[f'    (h{i} : {pred(l)})'for i,l in enumerate(c)],'    : False := by']
 for n in steps[k]:out.append(f'  have row{n} := fact{n} v rows')
 out.append('  grind');out.append('')
out+=['end W40SmallCore',*['#print axioms W40SmallCore.core'+str(r['case']) for r in sels]]
p.write_text('\n'.join(out)+'\n')
print(len(sels),len(required),p.stat().st_size,flush=True)
