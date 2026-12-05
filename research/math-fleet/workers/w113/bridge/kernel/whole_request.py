"""Reconstruct an original or hosted C00 export and bind it to its compiled proof source."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

BASE=Path('research/math-fleet/workers/w113')
EXPORT=BASE/'search/endpoint-c00-export'
BRIDGE=BASE/'bridge'
ROOT=Path('evidence')
BRIDGE_SHA='779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'

def digest(file):
    with file.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()

def read(file):return json.loads(file.read_bytes())

def materialize(path,record):
    dest=ROOT/path
    if record['git_paths']!=[str(path)]:
        parts=read(ROOT/(str(path)+'.parts.json'))
        assert parts['path']==str(path) and parts['bytes']==record['bytes'] and parts['sha256']==record['sha256']
        assert record['git_paths']==[p['path'] for p in parts['parts']]+[str(path)+'.parts.json']
        temp=dest.with_suffix('.reassembling')
        with temp.open('wb') as sink:
            for i,item in enumerate(parts['parts']):
                part=Path(str(path)+f'.part{i:03}')
                assert item['path']==str(part)
                source=ROOT/part
                assert source.stat().st_size==item['bytes'] and digest(source)==item['sha256']
                with source.open('rb') as stream:shutil.copyfileobj(stream,sink,1024*1024)
        temp.replace(dest)
    assert dest.is_file() and dest.stat().st_size==record['bytes'] and digest(dest)==record['sha256']
    return dest

def main():
    commit=os.environ['W113_EVIDENCE_SHA']
    assert re.fullmatch('[0-9a-f]{40}',commit)
    assert subprocess.check_output(['git','-C',str(ROOT),'rev-parse','HEAD'],text=True).strip()==commit
    mark=read(ROOT/EXPORT/'whole-cell-export.json')
    assert mark['cell']==0 and mark['whole_cell'] and mark['open_leaves']==0
    assert mark['closed_leaves']>0 and mark['verified_policies']>0
    name='original' if mark['route']=='original' else 'hosted'
    archive=BRIDGE/f'H1C00-{name}-modules.tar.xz'
    lowering=BASE/'checks'/f'C00-{name}-lowering.json'
    report=read(materialize(lowering,mark['delivery'][str(lowering)]))
    compiled=report['canonicalization']
    typed=report['literal_replay']
    assert report['modules']['archive_sha256']==mark['delivery'][str(archive)]['sha256']
    assert compiled['whole_cell'] and compiled['open_leaves']==0
    assert compiled['input_sha256']==mark['source_packet_sha256']
    assert compiled['lean_sha256']==typed['lean_sha256']
    assert typed['checked']['C00']['leaves']==mark['closed_leaves'] and typed['checked']['C00']['policies']==mark['verified_policies']
    source=materialize(archive,mark['delivery'][str(archive)])
    with tarfile.open(source,'r:xz') as tar:
        manifest=json.load(tar.extractfile('manifest.json'))
    assert manifest['entry']=='H1Cell00' and manifest['namespace']=='W113Vega13.C00'
    assert manifest['original_sha256']==typed['lean_sha256'] and manifest['leaves']==mark['closed_leaves']
    request={'archive':archive.name,'archive_sha256':digest(source),'source_sha256':typed['lean_sha256'],
             'bridge_sha256':BRIDGE_SHA,'namespace':manifest['namespace'],'leaves':mark['closed_leaves'],
             'policies':mark['verified_policies'],'registered_commit':commit,'canonical_source_sha256':mark['source_packet_sha256']}
    (ROOT/BRIDGE/'kernel/request.json').write_text(json.dumps(request,indent=2)+'\n')
    print(json.dumps(request),flush=True)

if __name__=='__main__':main()
