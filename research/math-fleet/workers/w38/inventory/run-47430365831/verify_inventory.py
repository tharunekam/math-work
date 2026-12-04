import pathlib,json,hashlib,zipfile,re,datetime,collections
p=pathlib.Path(__file__).resolve().parent
z=zipfile.ZipFile(p/'artifact.zip');rec=json.loads(z.read('PR_INVENTORY_RECEIPT.json'));pages=json.loads(z.read('PAGES.json'))
assert rec['status']=='PASS' and rec['error'] is None and rec['source_commit']=='ea63cbf8efa097c4b6b9715d358c1398b3b1ad9f'
for n,h in rec['output_files'].items():
 b=z.read(n);assert len(b)==h['bytes'] and hashlib.sha256(b).hexdigest()==h['sha256'],n
summary=[]
for scan in rec['completed_scans']:
 group=[r for r in pages if r['repository']==scan['repository'] and r['mode']==scan['mode']]
 assert len(group)==scan['pages'];assert group[0]['cursor_in'] is None
 assert all(group[i]['cursor_in']==group[i-1]['cursor_out'] for i in range(1,len(group)))
 assert [x['page'] for x in group]==list(range(1,len(group)+1))
 fn=scan['repository'].replace('/','__')+'__'+scan['mode']+'.jsonl'
 lines=[json.loads(l) for l in z.read(fn).splitlines()];assert len(lines)==len(group)
 nums=set();duplicate=0
 for a,b in zip(lines,group):
  assert a['response_sha256']==b['response_sha256'] and a['cursor_in']==b['cursor_in']
  assert a['page']['pageInfo']['endCursor']==b['cursor_out'] and len(a['page']['nodes'])==b['nodes']
  for node in a['page']['nodes']:
   duplicate+=node['number'] in nums;nums.add(node['number'])
   assert node['state']==('OPEN' if scan['mode']=='open' else 'MERGED')
 assert len(nums)==scan['unique_prs']
 if scan['termination']=='end_cursor':assert group[-1]['has_next'] is False
 else:assert all(n['updatedAt']<scan['cutoff'] for n in lines[-1]['page']['nodes'])
 summary.append({**scan,'duplicate_rows':duplicate})
idx=json.loads(z.read('PENDING_TARGET_INDEX.json'));assert len(idx)==rec['indexed_targets']
compact={k:[{'repository':r['repository'],'number':r['number'],'state':r['state'],'evidence':r['evidence']} for r in rows] for k,rows in idx.items()}
(p/'compact-target-index.json').write_text(json.dumps(compact,separators=(',',':'))+'\n')
rootset={k.split('.')[0].lower() for k in idx}
for fn in ['lefttosolve2__open-math-agents__open.jsonl','lefttosolve2__open-math-agents__recently_merged.jsonl']:
 for l in z.read(fn).splitlines():
  page=json.loads(l)
  for r in page['page']['nodes']:
   if r['state']=='MERGED' and r['updatedAt']<'2026-12-03T21:37:20Z':continue
   text=r['title']+'\n'+(r['body']or'')+'\n'+r['headRefName']
   for typ,letter,num in re.findall(r'(?i)(?<![a-z])(?:(MO|MSE|OEIS)[- _#:]?|(?<![a-z])(A))([0-9]{3,8})(?![0-9])',text):
    if letter.upper()=='A' or typ.upper()=='OEIS':rootset.add('oeis-a'+num)
    else:rootset.add(typ.lower()+'-'+num)
(p/'excluded-root-ids.json').write_text(json.dumps(sorted(rootset),indent=2)+'\n')
sourcep=p.parent/'context-47427830557'
src=json.loads((sourcep/'noncanonical_statement_sources.json').read_text());cat=json.loads((sourcep/'noncanonical_stated_catalog.json').read_text())
remaining={k:v for k,v in cat.items() if k.lower().split('.')[0] not in rootset}
(p/'remaining-stated-catalog.json').write_text(json.dumps(remaining,separators=(',',':'))+'\n')
uncon=json.loads((p.parent/'context-47426580256'/'noncanonical_uncontributed_catalog.json').read_text())
unc={k:v for k,v in uncon.items() if k.lower().split('.')[0] not in rootset}
(p/'remaining-uncontributed-catalog.json').write_text(json.dumps(unc,separators=(',',':'))+'\n')
verification={'schema_version':1,'status':'PASS','scope':'Root checked artifact digest, every output hash, cursor chaining, every row state, counts and termination; broad text normalization adds conservative exclusions. Not an atomic claim or freshness guarantee.','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'run_id':47430365831,'job_id':145381730889,'artifact_id':15895366454,'source_commit':rec['source_commit'],'archive_sha256':hashlib.sha256((p/'artifact.zip').read_bytes()).hexdigest(),'scans':summary,'output_files':rec['output_files'],'indexed_targets':len(idx),'normalized_excluded_roots':len(rootset),'stated_pool':len(cat),'stated_candidates_surviving_overlap':len(remaining),'uncontributed_pool':len(uncon),'uncontributed_candidates_surviving_overlap':len(unc),'derived_files':{q.name:{'bytes':q.stat().st_size,'sha256':hashlib.sha256(q.read_bytes()).hexdigest()} for q in p.glob('*.json') if q.name not in ['PAGES.json','PR_INVENTORY_RECEIPT.json','ROOT_VERIFIED_PR_INVENTORY.json']}}
(p/'ROOT_VERIFIED_PR_INVENTORY.json').write_text(json.dumps(verification,indent=2)+'\n')
print(json.dumps({'verification':verification,'stated_by_prefix':dict(collections.Counter(k.split('-')[0] for k in remaining)),'uncontributed_by_prefix':dict(collections.Counter(k.split('-')[0] for k in unc))},indent=2))
print('SHORTEST_STATED')
for k in sorted(remaining,key=lambda k:len(src[k]['content']))[:45]:
 print(json.dumps({'id':k,'source_bytes':len(src[k]['content']),'catalog':str(remaining[k])[:400]}))
