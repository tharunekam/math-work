from pathlib import Path
import json,subprocess,hashlib,time,os
here=Path(__file__).resolve().parent;d=here/'canonical178';p=d/'156-fully-reconstructed.u16';m=json.loads(Path('/home/agent/w117-compact-core/156-source-expected.json').read_text());record=json.loads((d/'156-fixed-prefix-deletions.json').read_text());assert hashlib.sha256(p.read_bytes()).hexdigest()==m['raw_sha256'];trials=[{'drop':[x['drop']],'state':'short-positive'} for x in record['results'] if x['pass']];g=m['guard'];checks=[]
for cap in [150000,1200000,m['original_words']]:
 if cap<m['original_words']:
  file=d/'156-deletion-prefix.u16';src=p.open('rb');file.write_bytes(src.read(cap*2));src.close()
 else:file=p
 for x in trials:
  if x['state'] not in ('short-positive','bounded-positive'):continue
  cmd=[str(here/'audit'),str(here.parent.parent/'w117-checker-dec07/original.cnf'),str(file),*map(str,[l for l in g if l not in x['drop']])];r=subprocess.run(cmd,text=True,capture_output=True);a=json.loads(r.stdout) if r.returncode==0 else {};x['state']=('whole-source-positive' if r.returncode==0 and not a['open'] and cap==m['original_words'] else 'bounded-positive' if r.returncode==0 else 'fixed-source-failed');checks.append({'drop':x['drop'],'prefix_words':cap,'exit':r.returncode,'error':r.stderr[:120],'nodes':a.get('nodes'),'open':len(a.get('open',[])),'state':x['state']})
 (d/'156-source-deletions.json').write_text(json.dumps({'guard':g,'original_raw_sha256':m['raw_sha256'],'trials':trials,'checks':checks,'full_complete':cap==m['original_words']},indent=2)+'\n');print(cap,[(x['drop'],x['state']) for x in trials],flush=True)
