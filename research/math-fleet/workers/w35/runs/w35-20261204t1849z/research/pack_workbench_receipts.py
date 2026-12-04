from pathlib import Path
import hashlib,io,json,tarfile,sys,gzip
W=Path(__file__).resolve().parent
A=W/'hosted-artifacts'
num=sys.argv[1]; archive=W/f'checkpoint{num}-hosted-receipts.tar.gz'; index=W/f'checkpoint{num}-hosted-receipts.json'
rows=[]; members=[]; sources=sorted(A.glob('forest-workbench-*-47437625840'))+sorted(A.glob('factor-v4-q7321-*-lane*'))
for p in sources:
    z=p/'artifact.zip'; au=p/('root-review.json' if p.name.startswith('factor') else 'audit.json')
    if not (z.exists() and au.exists()):continue
    audit=json.loads(au.read_text()); sha=hashlib.sha256(z.read_bytes()).hexdigest(); assert sha==audit.get('zip_sha256',audit.get('sha256'))
    row={'category':'factor' if p.name.startswith('factor') else 'Lean workbench','component':p.name,'artifact_id':audit['artifact_id'],'sha256':sha,'size':z.stat().st_size,'internal_checks':audit.get('supplied_hashes_verified',audit.get('manifests'))}
    if p.name.startswith('factor'):
        s=json.loads((p/'files/summary.json').read_text());assert s['environment']['commit']=='556b3af6b297f24dbf7f14d9f07ba6aba6b65196' and audit['run_id']==47432882975;lo=8000000+s['lane']*1000; sigma=s['completed_sigmas'];assert len(set(sigma))==len(sigma) and all(lo<=x<lo+16 for x in sigma); row.update(status=s['status'],part=s['entry_id'],lane=s['lane'],completed=len(sigma),factors=s['verified_factors'])
    else:
        assert audit['run_id']==47437625840 and ('evidence_commit' not in audit or audit['evidence_commit']=='bcf585f16f044059df5c2a1be8b9fd78e22daee1'); row.update(status=audit.get('stage_status',audit.get('engine_status',audit.get('status'))),lean_errors=audit.get('lean_errors',[]),axiom_audits=len(audit.get('axiom_audits',{})))
    rows.append(row);members += [z,au]
assert len({x['artifact_id'] for x in rows})==len(rows)
with open(archive,'wb') as raw,gzip.GzipFile(fileobj=raw,mode='wb',filename='',mtime=0,compresslevel=1) as gz,tarfile.open(fileobj=gz,mode='w') as t:
    for f in sorted(members):
        data=f.read_bytes();e=tarfile.TarInfo(f.relative_to(W).as_posix());e.size=len(data);e.mtime=0;e.mode=0o644;t.addfile(e,io.BytesIO(data))
blob=archive.read_bytes(); digest=hashlib.sha256(blob).hexdigest(); b=hashlib.sha1(b'blob '+str(len(blob)).encode()+b'\x00'+blob).hexdigest()
meta={'format':'Complete original GitHub-hosted artifact ZIPs plus local integrity audits','archive':archive.name,'size':len(blob),'sha256':digest,'git_blob':b,'members':len(members),'artifacts':rows,'formal_target_verified':False}
index.write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps({**{k:meta[k] for k in ['size','sha256','git_blob','members']},'ECM_completed':sum(x.get('completed',0) for x in rows),'lean':[(x['component'],x['status']) for x in rows if x['category']!='factor']}))
