"""Check exact and prerequisite paths from the original all-author changed-file inventory."""
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import json,gzip
here=Path(__file__).resolve().parent;p=here/'baseline-all-paths.zip'
assert sha256(p.read_bytes()).hexdigest()=='f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28'
targets=set(json.loads((here/'recent-physical/finite-current-targets.json').read_bytes())['prime_gap']['exact'])
parent='Erdos687.erdos_687.parts.iii.R3.H1.R1.H1'
bits=parent.split('.')
ancestors={'.'.join(bits[:i+1]) for i,s in enumerate(bits) if i==3 or i>3 and s.startswith('H')}
ancestor_paths={'proofs/'+a+suffix+'.lean' for a in ancestors for suffix in ('','.disproof')}
hits=[];seen={};names=0
with ZipFile(p) as z:
 assert z.testzip() is None
 clearance=json.loads(z.read('clearance.json'));gaps=json.loads(z.read('unresolved.json'));assert gaps==[]
 with z.open('current-changed-paths.jsonl.gz') as inner,gzip.GzipFile(fileobj=inner) as stream:
  for line in stream:
   row=json.loads(line);n=row['pr'];paths=row['paths'];num=row['changed']
   assert n not in seen and len(paths)==len(set(paths))
   if num is None:assert {194321:100795,194681:101539}.get(n)==len(paths)
   else: assert isinstance(num,int) and len(paths)>=num>=0
   seen[n]=row['head'];names+=len(paths)
   found=[v for v in paths if v in targets or v in ancestor_paths]
   if found:hits.append({'number':n,'base':row['base'],'head':row['head'],'matched':found,'paths':len(paths)})
assert len(seen)==6464
with ZipFile(here/'original-population.zip') as z:
 current=json.loads(gzip.decompress(z.read('lefttosolve2-census.json.gz')))
live={int(n):row['headRefOid'] for n,row in current['records'].items()}
same={n:h for n,h in seen.items() if live.get(n)==h}
r={'upstream':'lefttosolve2/open-math-agents','original_run':47542558178,'original_artifact':15947588488,'original_sha256':sha256(p.read_bytes()).hexdigest(),'previous_cutoff':clearance['terminal_profiles']['check_end'],'original_scope':clearance['scope'],'older_verified_heads':len(seen),'paths':names,'exact':sorted(targets),'ancestor_paths':sorted(ancestor_paths),'historical_matches':hits,'subsequent_immutable_population':{'original_cutoff':current['observed'],'complete':current['complete'],'heads_confirmed_identical':len(same),'matches_still_at_identical_head':[x for x in hits if x['number'] in same]},'scope':'Verified historical versions. A fresh complete population and delta are still required.'}
(here/'baseline-paths-reviewed.json').write_text(json.dumps(r,indent=2)+'\n');print(len(seen),len(same),names,len(hits),[(x['number'],x['matched']) for x in hits][:6])
