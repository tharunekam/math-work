"""Reconstruct an original or hosted C00 export and bind it to its compiled proof source."""
import hashlib
import importlib.util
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

def capacity(manifest, division, dynamic):
    # C04 sample -- 74 modules, 999 leaves, audited in bdbb31f6.
    # Integer milliseconds keep the lane choice reproducible.
    options=(8,16,32,64,128,256)
    def estimate(count):
        jobs=[]
        for lane,names in enumerate(division(manifest,count)):
            workers=[0,0]
            for name in names:
                size=manifest['modules'][name]['bytes']
                elapsed_ms=3916+(size*1564547+512000)//1024000
                k=min(range(2),key=workers.__getitem__)
                workers[k]+=elapsed_ms
            jobs.append({'lane':lane,'modules':names,'source_bytes':sum(manifest['modules'][k]['bytes'] for k in names),
                         'leaves':sum(len(manifest['modules'][k]['leaves']) for k in names),
                         'two_process_model_ms':max(workers),'margin_and_overhead_ms':(3*max(workers)+1)//2+600000})
        return jobs
    predicted={}
    for size in options:
        lanes=estimate(size)
        predicted[size]=max(r['margin_and_overhead_ms'] for r in lanes)
        if predicted[size]<=300*60000:break
    preferred=size
    chosen=preferred if dynamic else 8
    result={'sample_run':47496871673,'sample_commit':'bdbb31f6ecd907a0d7bff3aeffc7fd007960f48b',
            'sample_modules':74,'sample_leaves':999,'empirical_seconds_per_mib':1667.7307441424039,
            'model':'3916 ms startup plus 1564547/1024000 ms per source byte; two workers scheduled in descending byte order',
            'margin':'multiply active modeled time by 1.5, then add 600000 ms per lane',
            'scheduling_target_minutes':300,'job_time_limit_minutes':330,
            'dynamic_matrix_available':dynamic,'recommended_lanes':preferred,'selected_lanes':chosen,
            'estimated_peak_ms_by_lane_count':predicted,'within_330_minute_model':predicted[chosen]<=330*60000,
            'actual_source_modules':manifest['leaf_modules'],'actual_source_leaves':manifest['leaves'],
            'selected_layout':estimate(chosen)}
    return result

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
    kernel_file=Path(__file__).with_name('kernel.py')
    spec=importlib.util.spec_from_file_location('w113_capacity_kernel',kernel_file)
    kernel=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(kernel)
    plan=capacity(manifest,kernel.division,os.environ.get('W113_DYNAMIC_LANES')=='1')
    kernel.write(kernel.SH/'capacity.json',plan)
    request={'lane_count':plan['selected_lanes'],'archive':archive.name,'archive_sha256':digest(source),'source_sha256':typed['lean_sha256'],
             'bridge_sha256':BRIDGE_SHA,'namespace':manifest['namespace'],'leaves':mark['closed_leaves'],
             'policies':mark['verified_policies'],'registered_commit':commit,'canonical_source_sha256':mark['source_packet_sha256']}
    (ROOT/BRIDGE/'kernel/request.json').write_text(json.dumps(request,indent=2)+'\n')
    print(json.dumps(request),flush=True)

if __name__=='__main__':main()
