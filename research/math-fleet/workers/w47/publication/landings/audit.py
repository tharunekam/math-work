"""Compare authenticated fleet sources and all open contributor PR heads against canonical Git trees."""
import ast
import datetime as dt
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT=Path.cwd()
OUT=ROOT/'fleet-landing-audit'
OUT.mkdir(exist_ok=True)
HERE=ROOT/'evidence/research/math-fleet/workers/w47/publication/landings'
ARCH=ROOT/'record/verification/oma-publication/reconciliation/2026-12-05'
def git_api():
    source=ROOT/'baseline/research/math-fleet/workers/w245/publication/check_census.py'
    names={'cli','fetch','refs','tree_rows','fill_objects'}
    keep=[v for v in ast.parse(source.read_text(encoding='utf8')).body if isinstance(v,ast.FunctionDef) and v.name in names]
    assert {v.name for v in keep}==names
    ns={'re':re,'subprocess':subprocess}
    exec(compile(ast.Module(body=keep,type_ignores=[]),str(source),'exec'),ns)
    return tuple(ns[k] for k in ['cli','fetch','fill_objects'])
def main():
    prior=json.loads((ARCH/'intake-123-at-23134bd9.json').read_text(encoding='utf8'))
    signed=json.loads((ARCH/'signed-intake-65-at-23134bd9.json').read_text(encoding='utf8'))
    baseline={r['path']:r for r in prior['files']}
    live_root=ROOT/'live-intake'
    ready_file='verification/oma-publication/ready.json'
    ready=json.loads((live_root/ready_file).read_text(encoding='utf8'))
    manifest={}
    for item in ready['files']:
        path=item['path']
        assert path not in manifest and re.fullmatch('[0-9a-f]{40}',item['blob'])
        assert re.fullmatch('[0-9a-f]{64}',item['sha256'])
        older=baseline.get(path,{})
        manifest[path]={'source_blob':item['blob'],'source_sha256':item['sha256'],
                        'canonical_blob':older.get('canonical_blob'),'earliest_signed':older.get('earliest_signed')}
    ready_head=subprocess.check_output(['git','-C',str(live_root),'rev-parse','HEAD'],text=True).strip()
    ready_blob=subprocess.check_output(['git','-C',str(live_root),'rev-parse','HEAD:'+ready_file],text=True).strip()
    submissions={r['seq']:r for batch in signed['public_submissions'].values() for r in batch['receipts']}
    assert len(baseline)==123 and len(submissions)==67 and manifest
    prs=json.loads((HERE/'open-contributor-prs.json').read_text(encoding='utf8'))
    assert len(prs)==27 and all(p['state']=='open' and p['changed']==len(p['paths']) for p in prs)
    cli,fetch,fill=git_api()
    repo=OUT/'repo.git'
    cli('git','init','--bare',str(repo))
    url='https://github.com/lefttosolve2/open-math-agents.git'
    cli('git','-C',str(repo),'remote','add','upstream',url)
    revision=cli('git','ls-remote',url,'refs/heads/main').decode().split()[0]
    paths=sorted(set(manifest)|{r['path'] for r in submissions.values()}|{s for p in prs for pair in p['paths'] for s in pair})
    paths_below_root=[p for p in paths if '/' in p]
    assert len(paths)==len(paths_below_root)
    heads={r['head'] for r in prs}|{revision}
    direct=[p for p in paths if p.count('/')==1]
    deep=[p for p in paths if p.count('/')>1]
    assert all(p.count('/')==2 for p in deep)
    subdirs=sorted({p.rsplit('/',1)[0] for p in deep})
    trees=fill(repo,'upstream',heads,direct+subdirs)
    folder_objects={ds[d] for ds in trees.values() for d in subdirs if d in ds}
    if folder_objects:
        fetch(repo,'upstream',folder_objects)
    for ds in trees.values():
        for folder in subdirs:
            oid=ds.pop(folder,None)
            if oid is None:
                continue
            want=[p.rsplit('/',1)[1] for p in deep if p.rsplit('/',1)[0]==folder]
            raw=cli('git','-C',str(repo),'ls-tree','-z',oid,'--',*want)
            for line in raw.rstrip(b'\x00').split(b'\x00') if raw else []:
                meta,name=line.split(b'\t',1)
                ds[folder+'/'+name.decode()]=meta.decode().split()[2]
    official=trees[revision]
    changed=[]
    for path,row in manifest.items():
        actual=official.get(path)
        if (path in baseline and row['canonical_blob']!=actual) or (path not in baseline and actual is not None):
            changed.append({'path':path,'source':row['source_blob'],'before':row['canonical_blob'],'now':actual,
                            'landed_exact':actual==row['source_blob'],'earliest_signed':row['earliest_signed']})
    signed_out=[]
    for seq,r in sorted(submissions.items()):
        actual=official.get(r['path'])
        signed_out.append({'seq':seq,'path':r['path'],'source':r['gitBlob'],'source_sha256':r['sha256'],
                           'canonical':actual,'landed_exact':actual==r['gitBlob']})
    pr_out=[]
    for row in prs:
        comparison=[]
        for old,path in row['paths']:
            head=trees[row['head']].get(path)
            main=official.get(path)
            comparison.append(dict(path=path,head=head,canonical=main,landed_exact=bool(head and main==head)))
        pr_out.append({'pr':row['pr'],'head':row['head'],'base_at_observation':row['base'],
                       'source_file_count':row['changed'],'files':comparison})
    check={r['path']:r['source_sha256'] for r in signed_out if r['landed_exact']}
    check.update({r['path']:manifest[r['path']]['source_sha256'] for r in changed if r['landed_exact']})
    actual_hashes={}
    if check:
        fetch(repo,'upstream',[official[p] for p in check])
        for p,expected in check.items():
            raw=cli('git','-C',str(repo),'cat-file','blob',official[p]);value=hashlib.sha256(raw).hexdigest()
            assert value==expected
            actual_hashes[p]=value
    new_intake=[{'path':p,'source':manifest[p]['source_blob'],'source_sha256':manifest[p]['source_sha256'],
                 'canonical':official.get(p),'landed_exact':official.get(p)==manifest[p]['source_blob']}
                for p in sorted(set(manifest)-set(baseline))]
    record={'ready_head':ready_head,'ready_blob':ready_blob,'new_intake':new_intake,
            'no_longer_in_ready_manifest':sorted(set(baseline)-set(manifest)),'as_of':dt.datetime.now(dt.timezone.utc).isoformat(),'canonical':revision,'previous_canonical':prior['canonical'],
            'owner_released_files':len(manifest),'new_manifest_changes':changed,'authenticated_rows':signed_out,
            'signed_changes_count':len([r for r in signed_out if r['landed_exact']]),'real_blob_sha256':actual_hashes,
            'exact_open_pr_heads':pr_out,'current_manifest':{p:official.get(p) for p in sorted(manifest)}}
    (OUT/'receipt.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n',encoding='utf8')
    print('FLEET_LANDING_RECEIPT',json.dumps(record,separators=(',',':')),flush=True)
if __name__=='__main__': main()
