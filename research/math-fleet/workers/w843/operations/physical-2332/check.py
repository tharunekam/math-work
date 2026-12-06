"""Summarize complete physically inspected PR slices, explicitly distinguishing old canonical entries."""
import gzip,hashlib,json,re,sys
from pathlib import Path
base=Path(__file__).resolve().parent
path=base/'recent-physical'
baseline=json.loads(gzip.decompress((base/'result/fork.json.gz').read_bytes()))
refs=gzip.decompress((base/'pull-refs.json.gz').read_bytes())
advertisement=json.loads((base/'pull-refs-summary.json').read_bytes())
assert hashlib.sha256(refs).hexdigest()==advertisement['sha256_uncompressed']
ids=json.loads(refs); expected=sorted(ids,key=int,reverse=True)
greatest=int(sys.argv[1])
out=[]; observed={}; matches=[]; wanted=None
for start in range(0,greatest,128):
 end=min(start+128,greatest)
 raw=(path/(str(start)+'-'+str(end)+'.json')).read_bytes()
 x=json.loads(raw); result=x['result']
 selected={n:ids[n] for n in expected[start:end]}
 assert result['all_objects_verified'] and selected==x['heads']
 assert result['named_refs']==len(selected) and result['distinct_heads']==len(set(selected.values()))
 assert set(selected).isdisjoint(observed)
 assert not wanted or wanted==x['targets']
 wanted=x['targets']; observed.update(selected)
 for m in result['matches']:
  assert selected[m['name']]==m['head']
  if m['path'] in wanted or m['blob']!=baseline['canonical_relevant_files'].get(m['path']):matches.append(m)
 out.append({'first_offset':start,'end_offset':end,'slice_sha256':hashlib.sha256(raw).hexdigest(),'direct_and_alternative_hits':len(result['matches']),'root_count':result['root_count'],'directory_count':result['directories'],'finished':x['finished']})
audit={'advertisement':advertisement,'reader_source':'707fa54bc0d225aa7966e323fc8e234b0e29d3ba','baseline_main':baseline['canonical'],'canonical_relevant_files':baseline['canonical_relevant_files'],'inspected':len(observed),'last_pr':min(map(int,observed)),'first_pr':max(map(int,observed)),'targets':wanted,'slices':out,'noncanonical_or_requested_path_matches':matches,'scope':'Every advertised PR head in the specified consecutive reverse-number range was directly scanned. This includes closed PRs. Open and recent merges outside this range are separate.'}
summary=path/('checked-0-'+str(greatest)+'.json')
summary.write_text(json.dumps(audit,indent=2)+'\n')
assert not matches, matches
print('directly inspected',len(observed),'heads;',sum(v['direct_and_alternative_hits'] for v in out),'canonical alternative appearances;',len(matches),'new or competing paths')
