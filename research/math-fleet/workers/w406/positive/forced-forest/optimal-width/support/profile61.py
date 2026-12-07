"""Instrument the published complete prime-61 doubling replay to measure certified-factor coverage."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

here=Path(__file__).resolve().parent
donor=here.parent/'outer61-table'
replay=donor/'replay_doubling.mjs'
source=donor/'Direct61.lean'
if not replay.exists():
    donor=here.parents[2]/'fallback/separate-rows'
    replay=donor/'doubling/replay_doubling.mjs'
    choices=[p for p in (donor/'proofs').glob('*.lean') if hashlib.sha1(('blob '+str(p.stat().st_size)+'\0').encode()+p.read_bytes()).hexdigest()=='c7ce4d029212f9cd7061ee53ef821992dcff780f']
    [source]=choices
script=replay.read_text()
anchor='    const composite = q => ds.some(d => 1n < d && d < q && q % d === 0n)'
assert script.count(anchor)==1
s="""
    const composite = q => {
      const ds0=ds.filter(d => 1n<d && d<q && q%d===0n);
      if(!ds0.length) return false;
      const v=q.toString();
      const entry=calls.get(v);
      if(entry){entry[1]++;}else calls.set(v,[v,1,ds0[0].toString()]);
      return true;
    }"""
script=script.replace(anchor,s).replace('  for (const r of records) {','  const calls=new Map();\n  for (const r of records) {')
script=script.replace('  const calls=new Map();','  const calls=new Map(), survivors=new Map();')
script=script.replace('if(child!==undefined){out.edges++;','if(child!==undefined){survivors.set(q.toString(),1+(survivors.get(q.toString())||0));out.edges++;')
script=script.replace('  return out\n}',"  out.composite_calls=[...calls.values()];\n  out.survivor_inputs=[...survivors];\n  return out\n}")
local=here/'Prime61RangeReplay.mjs';local.write_text(script)
r=subprocess.run(['node',str(local),str(source)],capture_output=True,text=True,check=True)
result=json.loads(r.stdout)
samples=result.pop('composite_calls')
survivors=result.pop('survivor_inputs')
assert sum(n for q,n in survivors)==2922
(here/'prime61-surviving-inputs.json').write_text(json.dumps(survivors,separators=(',',':'))+'\n')
(here/'prime61-query-inputs.json').write_text(json.dumps(samples,separators=(',',':'))+'\n')
assert sum(x[1] for x in samples)==89023
oldfreq=here.parent/'full-lifted/residual-profile.json'
if not oldfreq.exists():oldfreq=here.parents[2]/'compact-release/predict-cutoffs/cached-search/cache-plan.json'
stored={int(r[0]) for r in json.loads(oldfreq.read_text())['rows'] if r is not None}
out={'original_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
     'price_and_edge_counter_replay':result,'checked_integer_queries':len(samples),'total_occurrences':89023,
     'separation':{},'retained_positive_factor_bank':{}}
for val,count,divisor in samples:
    q=int(val);d=int(divisor);assert 1<d<q and q%d==0
    tiny=q>13 and any(q%p==0 for p in [3,5,7,11,13])
    hasRange=17<=q<26569 and not tiny and q%2==1
    label='already_small_divisor' if tiny else ('both' if q in stored and hasRange else '970_profile_only' if q in stored else 'new_range_only' if hasRange else 'original_fallback')
    for name,key in [(label,'separation'),(str(d),'retained_positive_factor_bank')]:
        old=out[key].setdefault(name,[0,0]);old[0]+=1;old[1]+=count
out['retained_positive_factor_bank']=sorted([[int(k),*v] for k,v in out['retained_positive_factor_bank'].items()],key=lambda x:-x[-1])
(here/'prime61-query-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['checked_integer_queries'],out['separation'])
