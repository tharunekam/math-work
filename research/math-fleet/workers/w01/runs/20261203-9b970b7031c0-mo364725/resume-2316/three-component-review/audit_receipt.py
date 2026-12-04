from pathlib import Path
import hashlib,json,datetime
root=Path(__file__).parent.resolve();res=root.parent;dense=res/'dense-geometry';cl=res/'two-component-review'/'three-component'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
a=read(root/'all-locked.json');up=read(cl/'all-locked-classification.json')
assert a['support_counts']==up['counts']
for sol in a['solutions']:
    sr=next(s for s in up['survivors'] if s['mask']==sol['mask'])
    assert sorted(sr['types'])==sorted(sol['core']+sol['even_axes'])
    p2=sr['types'].index([0,3,0])
    rows=sorted([[(v,c) for v,c in zip(sr['types'],r) if c] for r in sr['relations'] if r[p2]])
    assert rows==[[(v,c) for v,c in r] for r in sol['P2_relations']]
rr=read(root/'even.json');assert rr['counts']==read(cl/'even-triples-classification.json')['counts']
raw=read(dense/'twelve_orbits_geometric_check.json')
for k,r in rr['locked_supports'].items():
 assert r['rank']==raw[k]['exact_rank'] and r['required']==raw[k]['required_rank'] and r['relation_count']==len(raw[k]['possible_nonzero_relations'])
assert all(x['row_count']==288 and x['minimum_unit_minors']==2 for x in a['ten_core_splits'])
sources=[dense/(k+'.md') for k in ['THREE-EDGE-COMPONENTS','THREE-COMPONENTS-WITHOUT-RAINBOW','ALL-THREE-EVEN-AXES','SIMPLE-CYCLE-SINK','INCOMING-CYCLE-EXCHANGES','NO-THREE-LABEL-TRIANGLES','TWO-EDGE-COMPONENTS','SIX-EVEN-AXIS-ORBITS-REVIEW']]
sources+=[cl/k for k in ['all-locked-classification.json','locked-rainbow-relations.json','even-triples-classification.json']]
sources+=[dense/(k+'.json') for k in ['twelve_orbits_geometric_check','split_monochrome_certificate','ten_type_split_certificate']]
sources+=[res/'split-tree-review'/'rainbow-core-receipt.json']
files=['AUDIT.md','incidence.py','sink.py','sink.json','even.py','even.json','splits.py','splits.json','all_locked.py','all-locked.json','audit_receipt.py']
audit={'review':'accepted ordinary proof of fixed-apex integral completion in the at-most-three-component chart','as_of_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'worker':'w01','original':'mo-364725','original_status':'open','inputs_sha256':{str(p.relative_to(res)):sha(p) for p in sources},'artifacts_sha256':{k:sha(root/k) for k in files},'commands':['python sink.py > sink.json','python even.py > even.json','python splits.py > splits.json','python all_locked.py > all-locked.json','python audit_receipt.py'],'sink':read(root/'sink.json'),'all_optional_supports':a['support_counts'],'complete_sieve_mask_ids':[x['mask'] for x in a['solutions']],'forced_patterns':2,'ten_column_split_rows_per_pattern':288,'minimum_unit_four_minors':2,'official_catalog_run':False,'lean_checked_in_this_packet':False}
(root/'receipt.json').write_text(json.dumps(audit,indent=2)+'\n')
(root/'SHA256SUMS').write_text(''.join(sha(root/k)+'  '+k+'\n' for k in files+['receipt.json']))
