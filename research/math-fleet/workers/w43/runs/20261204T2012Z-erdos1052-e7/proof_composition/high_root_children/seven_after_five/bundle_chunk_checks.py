"""Archive or restore exact source and passing receipts for all 99 sibling chunks."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('action',choices=['pack','restore'])
args=parser.parse_args()
root=Path(__file__).resolve().parent
archive=root/'chunk_proofs.jsonl.gz.b64'
plan=json.loads((root/'plan.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
if args.action=='pack':
    records=[]
    scopes={13:0,17:0,19:0}
    elapsed=0.0
    max_rss=0
    for c in plan:
        name=c['name']
        source=(root/'generated'/(name+'.lean')).read_bytes()
        raw=(root/'receipts'/(name+'.json')).read_bytes()
        receipt=json.loads(raw)
        row=receipt['command']
        assert receipt['status']=='PASS' and receipt['real_nodes']==c['real_nodes'] and receipt['cut_ids']==c['cuts']
        assert row['source_sha256']==sha(source) and row['exit_status']==0 and not row['timed_out']
        assert row['source_unchanged_during_compile'] and not row['forbidden_tokens_outside_comments'] and not receipt['unapproved_axioms']
        assert receipt['plan_sha256']==sha((root/'plan.json').read_bytes())
        assert receipt['driver_sha256']==sha((root/'check_chunks.py').read_bytes())
        assert receipt['axiom_reports']==[['SevenHigh.RealSiblings.'+name+'.checked','propext, Quot.sound']]
        assert all(any(prev['prime']==c['prime'] and prev['id']==i for prev in plan) for i in c['cuts'])
        scopes[c['prime']]+=c['real_nodes']
        elapsed+=row['elapsed_seconds']
        max_rss=max(max_rss,row['peak_rss_kib'])
        records.append({'module':name,'source_sha256':sha(source),'source':source.decode(),'receipt_sha256':sha(raw),'receipt':raw.decode()})
    assert scopes=={13:402,17:6,19:4}
    content=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in records).encode()
    archive.write_bytes(base64.encodebytes(gzip.compress(content,compresslevel=9,mtime=0)))
    summary={'status':'ALL_99_CHUNK_BOOLEAN_CHECKS_PASS','nodes_by_sibling':scopes,'chunk_count':len(plan),'opaque_joins_required':sum(len(c['cuts']) for c in plan),'total_checker_seconds':round(elapsed,6),'peak_rss_kib':max_rss,'axioms_per_check':['propext','Quot.sound'],'archive_sha256':sha(archive.read_bytes()),'archive_bytes':archive.stat().st_size,'full_mathematical_application':'pending','exact_catalog_target_proved':False}
    (root/'chunk_checks_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
else:
    lookup={c['name'] for c in plan}
    records=list(map(json.loads,gzip.decompress(base64.b64decode(archive.read_bytes())).splitlines()))
    assert len(records)==len(lookup) and {r['module'] for r in records}==lookup
    for r in records:
        name=r['module']
        for key,folder,suffix in [('source','generated','.lean'),('receipt','receipts','.json')]:
            raw=r[key].encode()
            assert sha(raw)==r[key+'_sha256']
            p=root/folder/(name+suffix)
            if p.exists() and p.read_bytes()!=raw:raise FileExistsError(p)
            p.parent.mkdir(exist_ok=True)
            p.write_bytes(raw)
print(sha(archive.read_bytes()),archive.stat().st_size)
