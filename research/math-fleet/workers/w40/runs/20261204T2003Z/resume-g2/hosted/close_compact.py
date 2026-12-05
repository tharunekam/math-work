"""Reconcile every case receipt against the independently downloaded completed GitHub Actions index."""
import argparse
import json
from pathlib import Path
from zipfile import ZipFile

import compact_cases as cases
import compact_link as link
import review_compact as audit


def close(artifact, meta, run, folder):
    node_ids=set(cases.selected())
    index=json.loads((folder/'index.json').read_bytes())
    if (run['id']!=link.RUN or run['head_sha']!=link.HEAD or run['status']!='completed'
        or run['conclusion']!='success' or meta['workflow_run']['id']!=run['id']
        or meta['workflow_run']['head_sha']!=run['head_sha']
        or meta['name']!='w40-compact-95-index-'+run['head_sha']):
        raise ValueError('Wrong run, state, or aggregate artifact')
    if (set(index['verified_cases'])!=node_ids or index.get('incomplete_cases') or
        index['revision']!=run['head_sha'] or index['run_id']!=run['id'] or index['verified_count']!=95):
        raise ValueError('Independent audit is incomplete')
    with ZipFile(artifact) as archive:
        audit.verify_archive(archive,meta,artifact)
        if archive.namelist()!=['verified-cases.json']:
            raise ValueError('Unexpected aggregate archive members')
        raw=archive.read('verified-cases.json')
        final=json.loads(raw)
    if (set(final['cases'])!=node_ids or final['revision']!=index['revision']
        or final['base_sha256']!=audit.file_hash(folder/'base.json')
        or final['lean_version']!=index['base']['lean_version']):
        raise ValueError('Independent audit and final index disagree on prerequisites or cases')
    for k in sorted(node_ids):
        with ZipFile(folder/'cases'/(k+'.zip')) as z:
            row=audit.case(z,{},folder,k)
        for key in ['source_sha256','olean_sha256','receipt_sha256']:
            if row[key]!=index['verified_cases'][k][key] or row[key]!=final['cases'][k][key]:
                raise ValueError(k+' differs on '+key)
    summary=dict(run_id=run['id'],head_sha=run['head_sha'],conclusion=run['conclusion'],
                 url=run['html_url'],artifact_id=meta['id'],artifact_sha256=meta['digest'].removeprefix('sha256:'),
                 archive_bytes=meta['size_in_bytes'],index_sha256=audit.hash_bytes(raw),
                 base_sha256=final['base_sha256'],independent_index_sha256=audit.file_hash(folder/'index.json'),
                 verified_count=95,component_proofs=sum(x['component_count'] for x in index['verified_cases'].values()),
                 kernel_seconds=round(sum(x['kernel_seconds'] for x in index['verified_cases'].values()),3),
                 scope='All 95 geometric case outcomes for the 61-reflected-unit-pair cover. Upstream H1 binding has its own kernel job.')
    (folder/'verified-cases.json').write_bytes(raw)
    cases.dump(folder/'verified-complete.json',summary)
    return summary


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['artifact','metadata','run','folder']:p.add_argument(name,type=Path)
    a=p.parse_args()
    print(json.dumps(close(a.artifact,json.loads(a.metadata.read_bytes()),json.loads(a.run.read_bytes()),a.folder),indent=2))
